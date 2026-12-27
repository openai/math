module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Bulb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Intake
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# Connecting the seal to the disk
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Canister
open Landing

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

section
variable {A B A' B' Z : C} (s : BinSum A B) (t : BinSum A' B')
  (H : Z ⟶ A) (j : Z ⟶ B) (U : Subobject A)
  (f : A ⟶ A') (g : B ⟶ B')

namespace tilt

lemma push_forward :
    (tilt s H j U).push (s.map t f g) = tilt t (H ≫ f) (j ≫ g) (U.push f) := by
  have e : s.lift H j ≫ s.map t f g = t.lift (H ≫ f) (j ≫ g) := t.hom_ext (by simp) (by simp)
  rw [tilt, push_sup, ← push_comp, BinSum.inl_map, push_comp, ← image_comp, e]
  rfl

lemma mono_forward [Mono j] [Mono f] [Mono (j ≫ g)] :
    Mono ((tilt s H j U).arrow ≫ s.map t f g) := by
  apply mono_of_cancel_zero
  intro _ z e
  have h₁ : z ≫ (tilt s H j U).arrow ≫ s.fst = 0 := by
    rw [← cancel_mono f, assoc, assoc, ← BinSum.map_fst s t f g, ← assoc _ (s.map ..),
      ← assoc, e, zero_comp, zero_comp]
  have h₂ : (tilt s H j U).arrow ≫ s.snd = (duo s H j U).snd ≫ j := by
    rw [duo_arrow, join_snd]
  have h₃ : z ≫ (duo s H j U).snd = 0 := by
    rw [← cancel_mono (j ≫ g), assoc, ← assoc _ j, ← h₂, assoc, ← BinSum.map_snd s t f g,
      ← assoc _ (s.map ..), ← assoc, e, zero_comp, zero_comp]
  rw [← cancel_mono (tilt s H j U).arrow, zero_comp]
  exact s.hom_ext (by rw [assoc, h₁, zero_comp]) (by rw [assoc, h₂, ← assoc, h₃, zero_comp, zero_comp])

end tilt
end

section
variable {A B W X Y Z : C}

/-- If the kernel splits, one can lift. -/
lemma lift_split (i : A ⟶ B) (t : B ⟶ Y) (f : Z ⟶ Y)
    (ker : kernelSubobject t = imageSubobject i)
    (h : imageSubobject f ≤ imageSubobject t)
    (sp : IsSplitMono i) :
    ∃ z, z ≫ t = f := by
  let g := factorThruImageSubobject t
  have et : g ≫ (imageSubobject t).arrow = t := by simp [g]
  let w := 𝟙 B - retraction i ≫ i
  have hw : kernel.ι g ≫ w = 0 := by
    rw [← image_le_kernel_iff, imageSubobject_mono]
    change kernelSubobject g ≤ _
    rw [← kernelSubobject_comp_mono _ (imageSubobject t).arrow, ← pull_bot, et, pull_bot, ker, image_le_kernel_iff]
    simp [w]
  let z := (ExactPair.kernel g).desc w hw
  have hz : g ≫ z = w := (ExactPair.kernel g).g_desc ..
  have ez : z ≫ t = (imageSubobject t).arrow := by
    rw [← cancel_epi g, ← assoc, hz, et]
    simp [w, image_le_kernel_iff.mp ker.ge]
  exact ⟨(imageSubobject t).factorThru _ (image_le_iff.mp h) ≫ z, by simp [ez]⟩

/-- Matching modulo M, with section in stage B. -/
lemma matcher (ι : A ⟶ B) (u : B ⟶ X) [Mono u]
    (f : X ⟶ Y) (M : Subobject Y) (e : Z ⟶ Y)
    (pull : M.pull f = imageSubobject (ι ≫ u))
    (h : imageSubobject e ≤ M ⊔ imageSubobject (u ≫ f))
    (sp : IsSplitMono ι) :
    ∃ z, imageSubobject (z ≫ u ≫ f - e) ≤ M := by
  obtain ⟨z, hz⟩ := lift_split ι (u ≫ f ≫ M.proj) (e ≫ M.proj)
    (by rw [← pull_bot, pull_comp, pull_comp, pull_proj_bot, pull, image_comp, pull_push_of_mono])
    (by rw [image_comp]
        have ht := push_mono M.proj h
        have m : M.push M.proj = ⊥ := by rw [← le_bot_iff, push_le_iff_le_pull, pull_proj_bot]
        simpa only [push_sup, m, bot_sup_eq, ← image_comp, assoc] using ht) sp
  exact ⟨z, by simp [im_le, hz]⟩

end

open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

/-- Backwards chain map, through collar. -/
lemma plug {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (M : ∀ i, Subobject (Y.X i))
    (h : ∀ i, Epi (f.f i ≫ (M i).proj))
    {G : CochainComplex C ℤ} (a : flask f ⟶ G)
    (U : ∀ i, Subobject (G.X i))
    (e : ∀ i, (flask.collar f M i).push (a.f i) = U i)
    (m : ∀ i, Mono ((flask.collar f M i).arrow ≫ a.f i)) :
    ∃ (g : G.IsSub U) (b : g.complex ⟶ flask f), QuasiIso b ∧
      b ≫ a = g.ι ∧
      ∀ i, imageSubobject (b.f i) = flask.collar f M i := by
  let c := flask.collar_sub f M
  have g : G.IsSub U := funext e ▸ c.push a
  let j := c.restrict g a fun i => (e i).le
  have w := c.restrict_ι g a fun i => (e i).le
  have hi (i) : IsIso (j.f i) := by
    rw [isIso_iff_mono_and_epi]
    have p : j.f i ≫ (U i).arrow = (flask.collar f M i).arrow ≫ a.f i :=
      congrArg (fun t => t.f i) w
    refine ⟨mono_of_mono_fac p, ?_⟩
    rw [← image_eq_top_iff]
    apply push_injective (U i).arrow
    rw [← image_comp, p, push_arrow_top]
    exact e i
  have := Hom.isIso_of_components j
  have := flask.collar_qi f M h
  refine ⟨g, inv j ≫ c.ι, by infer_instance, ?_, fun i => ?_⟩
  · rw [assoc, ← w, IsIso.inv_hom_id_assoc]
  · rw [comp_f, image_comp, image_eq_top_iff.mpr (by infer_instance)]
    exact push_arrow_top _

end BSD.P4.Canister

namespace BSD.P4.Canister
open Landing

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

open Local Filling P3.Paired _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H}

variable {R : CochainComplex C ℤ}
variable (P : Plan r j A) (s : Well r j A R)
namespace Well

abbrev slip (n i) := s.set (r.high n) i

abbrev patch (i) := imageSubobject (s.incl i)

section
omit [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

@[reassoc]
lemma inc_slip [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {r : Radius p} {j : ℕ} {H : Pair C ℤ} {A : PairedSlot p H}
    {R : CochainComplex C ℤ} (s : Well r j A R) {n m} (h : n ≤ m) (i) :
    Stock.inc (A.term i) (r.high_mono h) ≫ s.slip m i = s.slip n i := ofLE_comp_ofLE ..

@[reassoc]
lemma slip_d [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {r : Radius p} {j : ℕ} {H : Pair C ℤ} {A : PairedSlot p H}
    {R : CochainComplex C ℤ} (P : Plan r j A) (s : Well r j A R) (n i) :
    s.slip n i ≫ s.netC.d i (i + 1) = (P.move n i).restrict ≫ s.slip (n + j) (i + 1) := by
  rw [← cancel_mono (s.net (i + 1)).arrow]
  simp [slip, Buoy.set, Buoy.netC]

lemma swept [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {r : Radius p} {j : ℕ} {H : Pair C ℤ} {A : PairedSlot p H}
    {R : CochainComplex C ℤ} (s : Well r j A R)
    (i) : (⨆ n, (A.term i).U (r.high n) 0) = s.net i := by
  refine le_antisymm (iSup_le fun _ => s.le_all ..) ?_
  rw [s.net_eq]
  apply iSup_le
  intro b
  obtain ⟨n, hn⟩ := grid_cofinal p b
  exact le_iSup_of_le n ((A.term i).mono
    (hn.trans ((grid_strictMono p).monotone (Nat.le_add_left n r.q))) 0)

end

def duct (i) := directedCocone (S := fun n => (A.term i).U (r.high n) 0)
  (fun _ _ h => (A.term i).mono (r.high_mono h) 0) (s.net i) (fun _ => s.le_all ..)

def joined (i) : IsColimit (s.duct i) := by
  suffices ∀ (v : ℕ → Subobject (H.complex.X i)) (h : Monotone v) (w)
      (e : (⨆ n, v n) = w) (l : ∀ n, v n ≤ w), IsColimit (directedCocone h w l)
    from this _ _ _ (s.swept i) _
  rintro _ h _ rfl _
  exact directedIsColimit h

lemma slip_ext {X : C} {i} {f g : s.netC.X i ⟶ X}
    (h : ∀ n, s.slip n i ≫ f = s.slip n i ≫ g) : f = g :=
  (s.joined i).hom_ext h

lemma spools (i) : ∃ f : s.netC.X i ⟶ P.disk.complex.X i,
    ∀ n, s.slip n i ≫ f = P.J n i :=
  ⟨(s.joined i).desc ⟨_, ⟨(fun n => P.J n i), fun _ _ f =>
    (P.inc_J (leOfHom f) i).trans (comp_id _).symm⟩⟩, (s.joined i).fac _⟩

/-- Union embeds into the disk. -/
def feed : s.netC ⟶ P.disk.complex := CochainComplex.ofHom
  (fun i => (s.spools P i).choose) (by
    intro i
    apply s.slip_ext
    intro n
    rw [← assoc, (s.spools P i).choose_spec, P.J_next, s.slip_d_assoc P, (s.spools P _).choose_spec])

@[reassoc]
lemma slips (n i) : s.slip n i ≫ (s.feed P).f i = P.J n i := (s.spools P i).choose_spec _

attribute [local instance] IsFiltered.isConnected in
instance (i) : Mono ((s.feed P).f i) := by
  apply (s.joined i).mono_of_mono_comp
  intro n
  change Mono (s.slip n i ≫ _)
  rw [slips]
  infer_instance

include P in
lemma matchable (i) :
    ∃ z, imageSubobject (z ≫ s.slip j (i + 1) ≫ s.cross.f (i + 1) - s.incl i ≫ s.MC.d i (i + 1)) ≤ s.patch (i + 1) :=
  matcher _ (s.slip j (i + 1)) _ _ _ (by rw [s.inc_slip (Nat.zero_le j)]; exact s.stitch _) (s.shift i)
    (P.split (Nat.zero_le j) _)

def splice (i) : (s.M i : C) ⟶ Stock.stage r (A.term (i + 1)) j :=
  (s.matchable P i).choose

/-- Shear. -/
def y (i) := s.splice P i ≫ P.J j (i + 1)

lemma collar_eq (i) : flask.collar s.cross s.patch i =
    tilt (flask.split s.cross i) (s.splice P i ≫ s.slip j (i + 1))
      (s.incl i) (imageSubobject (s.slip 0 (i + 1))) := by
  rw [flask.collar_eq _ _ i (s.splice P i ≫ _) (s.incl i) rfl
    (by rw [assoc]; exact (s.matchable P i).choose_spec), s.stitch]

variable {P} {leak : P.disk.complex ⟶ R}
    (h : s.feed P ≫ leak = s.cross ≫ s.pr)

abbrev float := flask.send s.cross leak (s.feed P) s.pr h

def root (l : P.disk.complex ⟶ R) (i) :=
  tilt (flask.split l i) (s.y P i) (s.M i).arrow (P.Dry (i + 1))

lemma float_push (i) :
    (flask.collar s.cross s.patch i).push ((s.float h).f i) = s.root leak i := by
  rw [float, flask.send_f, s.collar_eq P, tilt.push_forward, assoc, slips,
    s.incl_pr, ← image_comp, slips, P.range_J_zero]
  rfl

lemma float_mono (i) :
    Mono ((flask.collar s.cross s.patch i).arrow ≫ (s.float h).f i) := by
  rw [float, flask.send_f]
  have hm : Mono (s.incl i ≫ s.pr.f i) := by rw [s.incl_pr]; infer_instance
  rw [s.collar_eq P]
  exact tilt.mono_forward ..

end Well

/-- Bulb produced from seal, including comparison arrows. -/
structure Flower (L : ∀ i, Subobject (R.X i)) extends Bulb P R s.M L where
  seam : s.feed P ≫ leak = s.cross ≫ s.pr
  anchor : toBulb.EU ⟶ flask s.cross
  qi : QuasiIso anchor
  anchor_float : anchor ≫ s.float seam = base.ι
  reach (i) : imageSubobject (anchor.f i) = flask.collar s.cross s.patch i

lemma Plan.mute (i) (h : IsZero (H.R i)) : IsZero (P.Y i) := by
  let lane := P.lane i
  have hz : IsZero (((A.lane i).U r.cut 0) : C) := by
    exact IsZero.of_mono ((A.lane i).U r.cut 0).arrow h
  apply (IsZero.iff_id_eq_zero _).mpr
  exact lane.stream_ext (P.rat_lane i) (lane.nozzle_sep r.cut)
    (.id (lane.nozzle_anti _)) (.zero _ _) (hz.eq_of_src ..)

namespace Spring
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {s} {L : ∀ i, Subobject (R.X i)} (h : Spring s L)

include h

lemma spout :
    ∃ (cost : ℤ → ℕ), Poly (↑) (fun i => (cost i : ℝ)) ∧
      ∃ l : P.disk.complex ⟶ R,
        s.feed P ≫ l = s.cross ≫ s.pr ∧
        ∀ i D (k : ℤ), (k : ℝ) ≤ Stock.thin r * D - cost i - 1 →
          MapsTo (l.f i) (P.volume i D) (scale p k (s.M i)) := by
  have sec := h.secure
  choose fees ee hf using fun n => (sec.decay (r.high n)).choose_poly
  obtain ⟨a, _, ha⟩ := sec.bounded.big.choose_poly
  obtain ⟨l, el, hl⟩ := P.tap R s.M s.rat sec.complete (fun i => ⟨_, ha i⟩)
    (fun n i => s.slip n i ≫ (s.cross ≫ s.pr).f i) fees
    (fun n i j k hk => (hf n i j).trans (scale_anti _ (by
      have hp : 0 < p.val := p.prop.pos
      rw [le_sub_iff_add_le, Int.natCast_ediv, Int.le_ediv_iff_mul_le (by positivity)]
      rw [le_sub_iff_add_le, fast, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hk
      exact_mod_cast hk) _))
    (fun n i => by rw [s.inc_slip_assoc (Nat.zero_le n)])
    (fun i => by rw [assoc, (s.cross ≫ s.pr).comm, s.slip_d_assoc P])
  refine ⟨_, ee 0, l, ?_, hl⟩
  ext i
  exact s.slip_ext (fun n => by rw [comp_f, s.slips_assoc, el])

omit h [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C] in
lemma bounded [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : Nat.Primes} {r : Radius p} {j : ℕ} {H : Pair C ℤ} {A : PairedSlot p H}
    {R : CochainComplex C ℤ} {s : Well r j A R} {L : ∀ i, Subobject (R.X i)}
    (h : Spring s L)
    : Adic.Bounded p (↑) L (fun i => L (i + 1)) (fun i => R.d i (i + 1)) :=
  h.secure.bounded.mono h.close.2 (h.close.1.reindex (· + 1) (by push_cast; growth_bound))

lemma pick {c : ℤ → ℕ} (hc : Poly (↑) (fun i => (c i : ℝ))) :
    ∃ m : Meter, ∀ i,
      Plan.loss r j (P.e i) ≤ m.g i ∧
      (c i : ℝ) + 1 ≤ m.g i ∧
      s.M i ≤ scale p (-m.g i) (L i) ∧
      MapsTo (R.d i (i + 1)) (L i) (scale p (-m.g i) (L (i + 1))) := by
  obtain ⟨a, ha, e⟩ := (h.close.1.big.and h.bounded.big).choose_poly
  have pl : Poly (↑) (fun i => max (Plan.loss r j (P.e i)) (max ((c i : ℝ) + 1) (a i))) := by
    have := P.poly
    unfold Plan.loss
    growth_bound
  obtain ⟨m, g⟩ := Meter.dominates pl
  refine ⟨m, fun i => ?_⟩
  have ⟨b, d⟩ := max_le_iff.mp (g i)
  have ⟨d, f⟩ := max_le_iff.mp d
  have f' : -m.g i ≤ -(a i : ℤ) := neg_le_neg (by exact_mod_cast f)
  exact ⟨b, d, ((scale_nat_gc ..).mp (e i).1).trans (scale_anti _ f' _),
    (e i).2.trans (scale_anti _ f' _)⟩

lemma disk_neg (i) (hi : i ≤ 0) : IsZero (P.disk.complex.X i) :=
  (IsZero.iff_id_eq_zero _).mpr ((P.bin i).hom_ext
    ((P.mute _ (h.mute _ (by omega))).eq_of_tgt ..)
    ((P.mute _ (h.mute _ hi)).eq_of_tgt ..))

lemma bloom (fee : ℕ) : ∃ f : Flower P s L, ∀ i, (fee : ℤ) ≤ f.m.swell i := by
  obtain ⟨c, hc, leak, seam, est⟩ := h.spout P
  obtain ⟨m, g⟩ := h.pick P (c := fun i => c i + fee) (by simpa using hc.add (.const _ (fee : ℝ)))
  simp only [Nat.cast_add] at g
  obtain ⟨base, anchor, qi, afloat, reach⟩ :=
    plug s.cross s.patch s.pushes (s.float seam) (s.root leak)
      (s.float_push seam) (s.float_mono seam)
  refine ⟨{
    leak := leak
    rat := s.rat
    m := m
    y := s.y P
    base := base
    loss := fun i => (g i).1
    comparison := fun i => (g i).2.2.1
    denom := fun i => (g i).2.2.2
    drips := fun i D k hk => est i D k (by linarith [(g i).2.1, show (0 : ℝ) ≤ fee by positivity])
    seam := seam
    anchor := anchor
    qi := qi
    anchor_float := afloat
    reach := reach
    spill := fun i => by
      apply le_trans (imageSubobject_comp_le ..)
      apply (P.J_cost (pace_slow _) j _).trans
      have b : (r.q : ℝ) * j ≤ m.g i := le_trans (le_add_of_nonneg_left (abs_nonneg _)) (g i).1
      exact scale_anti _ (neg_le_neg (by exact_mod_cast b)) _
    vanishing := fun i hi => ⟨by
      rw [← push_arrow_top (P.Dew (i + 1))]
      rw [(h.disk_neg P (i + 1) (by omega)).eq_of_tgt (P.Dew _).arrow 0, push_zero], h.blank i hi⟩
  }, fun i => le_trans ?_ (m.swell_ge i)⟩
  have b : (fee : ℝ) ≤ m.g i := by
    linarith [(g i).2.1, show (0 : ℝ) ≤ c i by positivity]
  have b : (fee : ℤ) ≤ m.g i := by exact_mod_cast b
  omega

end Spring

namespace Flower

variable {P s} {L : ∀ i, Subobject (R.X i)} (f : Flower P s L)

lemma measure (n i) :
    P.J n i ≫ f.leak.f i = s.boundary (r.high n) i := by
  rw [← s.slips, assoc, ← comp_f, f.seam]
  rfl

abbrev compare := s.float f.seam

instance : Mono f.anchor := mono_of_mono_fac f.anchor_float

lemma commute : f.anchor ≫ f.compare = f.grow ≫ f.burst ≫ f.put := by
  rw [f.grow_burst_put]
  exact f.anchor_float

/-- Criterion to lift a cycle. -/
lemma raise {X : C} (i) (z : X ⟶ (flask s.cross).X i)
    (closed : z ≫ (flask s.cross).d i (i + 1) = 0)
    (low : imageSubobject (z ≫ (flask.split s.cross i).snd) ≤ s.patch i) :
    ∃ x, x ≫ f.anchor.f i = z ∧ x ≫ f.EU.d i (i + 1) = 0 := by
  obtain ⟨x, hx⟩ := from_image
    (show imageSubobject z ≤ imageSubobject (f.anchor.f i) by
      rw [f.reach, flask.image_collar]
      exact ⟨low, by rw [← assoc, closed, zero_comp]; simp⟩)
  exact ⟨x, hx, by rw [← cancel_mono (f.anchor.f (i + 1)), assoc,
    ← f.anchor.comm, ← assoc, hx, closed, zero_comp]⟩

end Flower
end BSD.P4.Canister

end OAI.NumberTheory.BirchSwinnertonDyer
