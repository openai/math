module
public import OAI.NumberTheory.HeckeWeil.EN.Pith
public import OAI.NumberTheory.HeckeWeil.EN.TailRoll
public import OAI.NumberTheory.HeckeWeil.G.Gaussian
public import OAI.NumberTheory.HeckeWeil.G.Recode

/-!
# Recoding a Gaussian core into entropy geometry

The fitting core, i.e., region of core points fitting the anchors after upgrade,
yields an entropy geometry with tail flips. For tail factorization (`tailFactor`):
a fitting product of core points has fitting factors. For density of tail-fixed
points (`tailDense`): project core approximants to fitting core, still tail fixed.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.Extract

open Filter G Web

section

variable {F G J : Frame} {r : Recode F G}

lemma gate_split (f : Flips r) (n : ℕ) (A B : F) :
    f.gate n (A ▣ B) =
      (r.zip A B)⁻¹ᵍ ≫ᵍ f.gate n A ⊠ᵍ f.gate n B ≫ᵍ r.zip A B :=
  (Frame.seq_eq_iff_inv ..).mp (f.zip n A B).symm

lemma part_mix (f : Flips r) (n : ℕ) (A B C D : F) :
    r.zip _ _ ≫ᵍ r.map (F.shuffle A B C D) ≫ᵍ f.part n _ _ =
      f.part n A B ⊠ᵍ f.part n C D ≫ᵍ r.zip _ _ ≫ᵍ r.map (F.shuffle _ _ _ _) := by
  chase_gate [Flips.part, gate_split, Frame.shuffle]

lemma part_ten (f : Flips r) {A B : F} (n : ℕ) {W : Web G}
    (x : W (r A)) (y : W (r B)) :
    f.part n A B ▷ᵍ r.zip A B ▷ᵍ (x ⊗ᵍ y) =
      r.zip A B ▷ᵍ ((f.gate n A ▷ᵍ x) ⊗ᵍ y) := by
  simp [Flips.part]

/-- Restrict flip system along a further recoding. -/
abbrev flipOf (j : Recode J F) (f : Flips r) : Flips (j.trans r) where
  gate n A := f.gate n (j A)
  sq n A := f.sq n (j A)
  natural n _ _ g := f.natural n (j.map g)
  zip n A B := by
    rw [Recode.trans_zip, ← Frame.seq_seq, f.zip,
      Frame.seq_seq, ← f.natural, Frame.seq_seq]

lemma part_flipOf (j : Recode J F) (f : Flips r) (n : ℕ) (A B : J) :
    (flipOf j f).part n A B =
      (r.map (j.zip A B))⁻¹ᵍ ≫ᵍ f.part n (j A) (j B) ≫ᵍ r.map (j.zip A B) := by
  simp [Flips.part, Recode.trans_zip, Frame.seq_seq]
  rfl

end

variable {s : Scale} {A B : Reg s}
variable {F G : Frame} {W : Web F} [CompleteCat W] {V : Web G}
variable {j : Recode (frame s) F} {r : Recode F G}
variable (D : Anchors W j 1) (e : CEmb W V r)

lemma pushTen (j : Recode (frame s) F) {x : W (j A)} {y : W (j B)}
    (hx : Center x) (hy : Center y) :
    e.pt (j.zip A B ▷ᵍ (x ⊗ᵍ y)) = (j.trans r).zip A B ▷ᵍ (e.pt x ⊗ᵍ e.pt y) := by
  rw [e.act _ (hx.ten hy), e.ten hx hy, Recode.trans_zip, act_seq]

/-- Push anchors forward through a center embedding. -/
def push : Anchors V (j.trans r) 1 where
  line A t := e.pt (D.line A t)
  zero A := by rw [D.zero, e.zero]
  center A t := e.center (D.center ..)
  speed A _ _ := (e.dist (D.center ..) (D.center ..)).trans (D.speed ..)
  act g t := by rw [Recode.trans_map, ← e.act _ (D.center ..), D.act]
  ten A B t := by rw [← pushTen _ _ (D.center ..) (D.center ..), D.ten]
  control f _ _ h := by
    rw [← pushTen _ _ (D.center ..) (D.center ..), Recode.trans_map,
      ← e.act _ (((D.center ..).ten (D.center ..)).act _), D.control _ h]

/-- Include into the pushed anchors' setting. -/
abbrev pushInc : AnchorInc D (push D e) where
  i x := e.pt x
  line _ _ := rfl
  dist hx hy := e.dist hx hy
  act g := e.act (j.map g.up)
  ten := pushTen e j

variable [CompleteCat V] {e} {f : Flips r} (K : Core e f)

/-- Fitting core. -/
abbrev corePith : Pith (push D e) where
  set A := K.set (j A) ∩ {x | (push D e).Fits x}
  fits hx := hx.2
  closed A := (K.closed _).inter (fits_closed ..)
  convex _ := fun _ hx _ hy t => ⟨K.convex hx.1 hy.1 t, fits_chord hx.2 hy.2 t⟩
  line _ _ := ⟨K.incl (D.center ..), (push D e).fits_line ..⟩
  act g _ hx := ⟨K.act _ hx.1, Anchors.Fits.act hx.2 g⟩
  ten hx hy := ⟨by rw [Recode.trans_zip, act_seq]; exact K.act _ (K.ten hx.1 hy.1),
    Anchors.Fits.ten hx.2 hy.2⟩

local notation "p" => corePith D K
local notation "fl" => flipOf j f

lemma inside {x : W (j A)} (hx : D.Fits x) :
    (pushInc D e).i x ∈ (p).set A :=
  ⟨K.incl hx.center, (pushInc D e).fits hx⟩

/-- Decode initial fitting points in the fitting core. -/
abbrev decode := (p).decode (pushInc D e) (inside D K)

lemma val_decode {x : W (j A)} (hx : D.Fits x) :
    (p).val ((decode D K).get x) = e.pt x :=
  (p).val_decode (pushInc D e) (inside D K) hx

include K in
lemma gate_line (n : ℕ) (A t) : (fl).gate n A ▷ᵍ (push D e).line A t = (push D e).line A t :=
  K.flip_input n (D.center ..)

lemma actMem (g : (j.trans r) A ⟶ᵍ (j.trans r) A)
    (k : Set.MapsTo (V.act g) (K.set (j A)) (K.set (j A)))
    (l : ∀ t, g ▷ᵍ (push D e).line A t = (push D e).line A t) :
    Set.MapsTo (V.act g) ((p).set A) ((p).set A) := by
  intro x hx
  have m := (p).fits hx
  refine ⟨k hx.1, m.center.act _, fun t => ?_⟩
  rw [← l t, ← l (-t), Web.pair_act, Web.pair_act]
  exact m.defect t

lemma gateMem (n : ℕ) :
    Set.MapsTo (V.act ((fl).gate n A)) ((p).set A) ((p).set A) :=
  actMem D K _ (fun _ => K.flip_set n) (gate_line D K n _)

lemma partMem (n : ℕ) :
    Set.MapsTo (V.act ((fl).part n A B)) ((p).set (A ×ₑ B)) ((p).set (A ×ₑ B)) := by
  apply actMem
  · intro x hx
    rw [part_flipOf, ← r.map_inv, act_seq, act_seq]
    exact K.act _ (K.flip_part n _ _ (K.act _ hx))
  · intro t
    rw [← (push D e).ten A B, part_ten, gate_line D K]

lemma tailFactor (x : (p).geo (A ×ₑ B))
    (h : ∀ᶠ n in atTop, (fl).part n A B ▷ᵍ (p).val x = (p).val x) :
    x ∈ splitSet (p).geo A B := by
  let g := r.map (j.zip A B)
  have m : g⁻¹ᵍ ▷ᵍ (p).val x ∈ K.set (j A ▣ j B) := by
    rw [← r.map_inv]
    exact K.act _ ((p).mem x).1
  obtain ⟨y, hy, z, hz, e'⟩ := K.factor _ _ m (h.mono fun n hn => by
    rw [part_flipOf, act_seq, act_seq] at hn
    conv_rhs => rw [← hn]
    simp [g])
  have xy : (j.trans r).zip A B ▷ᵍ (y ⊗ᵍ z) = (p).val x := by
    rw [Recode.trans_zip, act_seq, e', act_inv]
  have fits : (push D e).Fits ((j.trans r).zip A B ▷ᵍ (y ⊗ᵍ z)) := by
    rw [xy]; exact (p).fits ((p).mem x)
  obtain ⟨fy, fz⟩ := fits_factors (K.center hy) (K.center hz) fits
  exact ⟨((p).pack y ⟨hy, fy⟩, (p).pack z ⟨hz, fz⟩), (p).ext xy⟩

lemma tailDense (A : Reg s) :
    Dense {x : (p).geo A | ∀ᶠ n in atTop, (fl).gate n A ▷ᵍ (p).val x = (p).val x} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, ⟨_, fix⟩, d⟩ :=
    Metric.mem_closure_iff.mp (K.tail_fixed _ ((p).mem x).1) ε hε
  have h := ((p).convex A).projects ((p).closed A).isComplete ⟨_, (p).mem x⟩ y
  refine ⟨(p).pack _ h.mem, fix.mono (fun n hn => ?_), (dist_projects h ((p).mem x)).trans_lt d⟩
  rw [(p).val_pack]
  change (fl).gate n A ▷ᵍ y = y at hn
  apply h.unique (gateMem D K n h.mem)
  conv_lhs => lhs; rw [← hn]
  rw [dist_act]

/-- Action of tail flips on fitting core. -/
def coreTail : Tail (p).geo where
  full n _ x := (p).pack _ (gateMem D K n ((p).mem x))
  part n _ _ x := (p).pack _ (partMem D K n ((p).mem x))
  iso n A B := Isometry.of_dist_eq fun x y =>
    V.dist_act ((fl).part n A B) ((p).val x) ((p).val y)
  ten n _ _ x y := (p).ext (part_ten fl n _ _)
  mixed n _ _ _ _ x y := (p).ext (by
    rw [(p).val_pack, (p).val_act, (p).val_ten, (p).val_act, (p).val_ten,
      (p).val_pack, (p).val_pack,
      ← act_seq, ← act_seq, Gate.up_inter, part_mix, act_seq, act_seq, Web.act_par])
  dense A := (tailDense D K A).mono (fun _ h => h.mono fun _ hn => (p).ext hn)
  factor h := tailFactor D K _ (h.mono fun _ hn => congrArg (p).val hn)

lemma val_part (n) (x : (p).geo (A ×ₑ B)) :
    (p).val ((coreTail D K).part n x) = (fl).part n A B ▷ᵍ (p).val x := rfl

end OAI.NumberTheory.HeckeWeil.Ent.Extract
