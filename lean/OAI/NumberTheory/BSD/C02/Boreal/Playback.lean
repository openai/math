module
public import OAI.NumberTheory.BSD.C02.Boreal.Weather
public import OAI.NumberTheory.HeckeWeil.EN.Value
public import OAI.NumberTheory.HeckeWeil.G.Install
public import OAI.NumberTheory.HeckeWeil.G.Whiten
import OAI.NumberTheory.BSD.C02.Boreal.ClimateTools
import OAI.NumberTheory.HeckeWeil.G.Route

@[expose] public section
noncomputable section

/-!
# Wiring lemmas for repeating controlled gates

An endogate on a product maps under recoding to a gate on a single
register. More convenient is the conjugate via the zip: an endogate
on the product of recoded registers (`wire`). Wirings transform neatly
under replication. We'll use this to propagate quantitative control.
-/

namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G Frame

variable {F : Frame}

/-- Intertwiner for endogates. -/
def Inter {A B : F} (a : A ⟶ᵍ A) (b : B ⟶ᵍ B) (g : A ⟶ᵍ B) : Prop :=
  a ≫ᵍ g = g ≫ᵍ b

namespace Inter

variable {A B C D : F} {a : A ⟶ᵍ A} {b : B ⟶ᵍ B} {c : C ⟶ᵍ C} {d : D ⟶ᵍ D}

lemma refl (a : A ⟶ᵍ A) : Inter a a (F.id _) := by simp [Inter]

lemma symm {g} (h : Inter a b g) : Inter b a g⁻¹ᵍ := by
  unfold Inter
  rw [← seq_cancel_left g, ← seq_seq, ← h, seq_seq, ← seq_seq g, seq_inv, id_seq, seq_id]

lemma trans {f g} (h : Inter a b f) (i : Inter b c g) : Inter a c (f ≫ᵍ g) := by
  unfold Inter
  rw [← seq_seq, h, seq_seq, i, seq_seq]

lemma par {f g} (h : Inter a b f) (i : Inter c d g) :
    Inter (a ⊠ᵍ c) (b ⊠ᵍ d) (f ⊠ᵍ g) := by
  unfold Inter
  rw [← par_seq, h, i, par_seq]

lemma map {f} (h : Inter a b f) {G : Frame} (r : Recode F G) :
    Inter (r.map a) (r.map b) (r.map f) := by
  unfold Inter
  rw [← r.map_seq, h, r.map_seq]

lemma zip (a : A ⟶ᵍ A) (b : B ⟶ᵍ B) {G : Frame} (r : Recode F G) :
    Inter (r.map a ⊠ᵍ r.map b) (r.map (a ⊠ᵍ b)) (r.zip A B) :=
  (r.zip_par a b).symm

lemma peel {f : A ⟶ᵍ B} {g} (i : Inter b c g) (h : Inter a c (f ≫ᵍ g)) :
    Inter a b f := by
  simpa only [seq_seq, seq_inv, seq_id] using h.trans i.symm

end Inter

variable {G : Frame} {A B : F}

/-- Two-register gate obtained from a single recoded endogate. -/
def wire (r : Recode F G) (g : A ▣ B ⟶ᵍ A ▣ B) : r A ▣ r B ⟶ᵍ r A ▣ r B :=
  r.zip A B ≫ᵍ r.map g ≫ᵍ (r.zip A B)⁻¹ᵍ

lemma wire_zip (r : Recode F G) (g : A ▣ B ⟶ᵍ A ▣ B) :
    Inter (wire r g) (r.map g) (r.zip A B) := by
  rw [Inter, wire, seq_seq, seq_seq, inv_seq_self, seq_id]

lemma zip_cons (r : Recode F G) (k : Recode G G) (A B : F) :
    (r.trans k.cons).zip A B =
      G.shuffle _ _ _ _ ≫ᵍ r.zip A B ⊠ᵍ (r.trans k).zip A B := by
  simp only [Recode.trans, Recode.cons, seq_seq, ← par_seq, id_seq]

lemma wire_cons (r : Recode F G) (k : Recode G G) (g : A ▣ B ⟶ᵍ A ▣ B) :
    Inter (wire (r.trans k.cons) g) (wire r g ⊠ᵍ wire (r.trans k) g) (G.shuffle ..) := by
  refine ((wire_zip ..).par (wire_zip ..)).peel ?_
  have e := wire_zip (r.trans k.cons) g
  rw [zip_cons] at e
  exact e

variable {A' B' : F}
variable {a : A ▣ B ⟶ᵍ A ▣ B} {b : A' ▣ B' ⟶ᵍ A' ▣ B'}
variable {c : (A ▣ A') ▣ B ▣ B' ⟶ᵍ (A ▣ A') ▣ B ▣ B'}

lemma wire_zip_shuffle (r : Recode F G) (h : Inter (a ⊠ᵍ b) c (F.shuffle ..)) :
    Inter (wire r a ⊠ᵍ wire r b) (wire r c)
      (G.shuffle _ _ _ _ ≫ᵍ r.zip A A' ⊠ᵍ r.zip B B') := by
  refine (wire_zip r c).peel ?_
  rw [seq_seq, ← r.zip_shuffle]
  exact ((wire_zip ..).par (wire_zip ..)).trans ((Inter.zip ..).trans (h.map r))

/-- Wiring a first copy, then an existing repetition.
`f` and `g` identify the repeated registers with single recoded
registers. If `b` corresponds to repeating `a`, and `c`
to the parallel product, we get the same after wiring. -/
lemma wire_stitch (r : Recode F G) (k : Recode G G)
    {f : k (r A) ⟶ᵍ r A'} {g : k (r B) ⟶ᵍ r B'}
    (h : Inter (wire (r.trans k) a) (wire r b) (f ⊠ᵍ g))
    (s : Inter (a ⊠ᵍ b) c (F.shuffle ..)) :
    Inter (wire (r.trans k.cons) a) (wire r c)
      ((G.id _ ⊠ᵍ f ≫ᵍ r.zip A A') ⊠ᵍ (G.id _ ⊠ᵍ g ≫ᵍ r.zip B B')) := by
  have H := (wire_cons r k a).trans (((Inter.refl _).par h).trans (wire_zip_shuffle r s))
  have E : G.shuffle _ _ _ _ ≫ᵍ G.id (r A ▣ r B) ⊠ᵍ f ⊠ᵍ g ≫ᵍ G.shuffle _ _ _ _ =
      (G.id _ ⊠ᵍ f) ⊠ᵍ G.id _ ⊠ᵍ g :=
    G.faithful (by simp [forall_pack])
  rw [par_seq, ← E, seq_seq, seq_seq]
  exact H

end OAI.NumberTheory.BSD.C02.Boreal

/-!
# Quantitative control toolkit
-/

namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G Ent Web

variable {s : Ent.Scale} {F : Frame} {W : Web F}

/-- Endogate displacement preserved by intertwining. -/
lemma Inter.dist {A B : F} {a : A ⟶ᵍ A} {b : B ⟶ᵍ B} {g}
    (h : Inter a b g) (x : W A) :
    dist (g ▷ᵍ x) (b ▷ᵍ g ▷ᵍ x) = dist x (a ▷ᵍ x) := by
  rw [← act_seq, ← h, act_seq, dist_act]

variable {r r' : Recode (frame s) F}
variable {Q : F} {A B A' B' : Reg s}

lemma shot_wire (g : Gate (A ×ₑ B) (A ×ₑ B)) (x : W (Q ▣ r A)) (y : W (r B)) :
    shot r g x y =
      let z := F.assoc Q (r A) (r B) ▷ᵍ (x ⊗ᵍ y)
      dist z ((F.id Q ⊠ᵍ wire r g.up) ▷ᵍ z) := by
  simp only [shot, act_seq]
  exact ((Inter.refl _).par (wire_zip ..)).dist _

lemma shot_inter
    {g : Gate (A ×ₑ B) (A ×ₑ B)} {g' : Gate (A' ×ₑ B') (A' ×ₑ B')}
    {u : r A ⟶ᵍ r' A'} {v : r B ⟶ᵍ r' B'}
    (h : Inter (wire r g.up) (wire r' g'.up) (u ⊠ᵍ v))
    (x : W (Q ▣ r A)) (y : W (r B)) :
    shot r' g' ((F.id Q ⊠ᵍ u) ▷ᵍ x) (v ▷ᵍ y) = shot r g x y := by
  have e : (F.id Q ⊠ᵍ u) ⊠ᵍ v ≫ᵍ F.assoc _ _ _ =
      F.assoc _ _ _ ≫ᵍ F.id Q ⊠ᵍ u ⊠ᵍ v :=
    F.faithful (by simp [Frame.forall_pack])
  simp only [shot_wire]
  rw [← act_par, ← act_seq _ _ (F.assoc ..), e, act_seq]
  exact ((Inter.refl _).par h).dist _

/-- Adding a spectator. -/
lemma shot_pad (g : Gate (A ×ₑ B) (A ×ₑ B))
    (x : W (Q ▣ r A)) (y : W (r B)) {U : F} (z : W U) :
    shot r g ((F.assoc U Q _)⁻¹ᵍ ▷ᵍ (z ⊗ᵍ x)) y = shot r g x y := by
  simp only [shot_wire]
  let m := F.assoc Q (r A) (r B) ▷ᵍ (x ⊗ᵍ y)
  have e :
      F.assoc (U ▣ Q) _ _ ▷ᵍ (((F.assoc U Q _)⁻¹ᵍ ▷ᵍ (z ⊗ᵍ x)) ⊗ᵍ y) =
      (F.assoc U Q _)⁻¹ᵍ ▷ᵍ (z ⊗ᵍ m) := by
    unfold m
    route_via F.assoc ..
  have i : Inter (F.id U ⊠ᵍ F.id Q ⊠ᵍ wire r g.up) (F.id (U ▣ Q) ⊠ᵍ wire r g.up)
      (F.assoc U Q _)⁻¹ᵍ :=
    F.faithful (by simp [Frame.forall_pack])
  rw [e, i.dist, act_par, act_id, dist_ten_l]

lemma shot_bare (g : Gate (A ×ₑ B) (A ×ₑ B)) (z : W Q)
    (x : W (r A)) (y : W (r B)) :
    shot r g (z ⊗ᵍ x) y =
      let m := r.zip A B ▷ᵍ (x ⊗ᵍ y)
      dist m (r.map g.up ▷ᵍ m) := by
  simp [shot]

end OAI.NumberTheory.BSD.C02.Boreal

namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G Ent Web

variable {s : Ent.Scale} {F : Frame} {W : Web F}
variable {r : Recode (frame s) F}

abbrev Ctrl (B C : Reg s) := ∀ i, B i → (C i ≃ C i)

variable {A B C D : Reg s}

abbrev Ctrl.prod (p : Ctrl A C) (q : Ctrl B D) : Ctrl (A ×ₑ B) (C ×ₑ D) :=
  fun i a => Equiv.prodCongr (p i a.1) (q i a.2)

abbrev trigger (f : Value A B) (p : Ctrl B C) :
    Gate (A ×ₑ C) (A ×ₑ C) :=
  Gate.ctrl (fun i a => p i (f i a))

/-- Quantitative control at all temperatures, with arbitrary spectator. -/
def Control (L : Temps r W) : Prop :=
  ∀ ⦃A B C : Reg s⦄ ⦃Q : F⦄ (x : W (Q ▣ r A)) (f : Value A B) (p : Ctrl B C) (t : ℝ),
    shot r (trigger f p) x (L C t) ≤ 16 * shot r (Gate.shear f) x (L B t)

lemma control_of_isTemps {L : Temps r W} (h : IsTemps L Set.univ) : Control L :=
  fun _ _ _ _ x f p t => h.ea x f p (Set.mem_univ t)

variable {k : Recode F F}

/-- A controlled gate and its comparison shear on the repeated registers
can be identified with such a pair on single labels. -/
def Replay (L : Temps r W) (k : Recode F F) (R : Temps (r.trans k) W) : Prop :=
  ∀ ⦃A B C⦄ (f : Value A B) (p : Ctrl B C),
    ∃ (A' B' C' : Reg s) (f' : Value A' B') (p' : Ctrl B' C')
      (u : k (r A) ⟶ᵍ r A') (v : k (r B) ⟶ᵍ r B') (w : k (r C) ⟶ᵍ r C'),
      Inter (wire (r.trans k) (Gate.shear f).up) (wire r (Gate.shear f').up) (u ⊠ᵍ v) ∧
      Inter (wire (r.trans k) (trigger f p).up) (wire r (trigger f' p').up) (u ⊠ᵍ w) ∧
      (∀ t, v ▷ᵍ R B t = L B' t) ∧ (∀ t, w ▷ᵍ R C t = L C' t)

variable {L : Temps r W} {R : Temps (r.trans k) W}

lemma Replay.control (h : Replay L k R) (c : Control L) : Control R := by
  intro A B C Q x f p t
  obtain ⟨A', B', C', f', p', u, v, w, h₁, h₂, hv, hw⟩ := h f p
  rw [← shot_inter h₁, ← shot_inter h₂, hv, hw]
  exact c _ _ _ _

lemma Replay.cons (h : Replay L k R) (hL : IsTemps L Set.univ) :
    Replay L k.cons (fun A t => L A t ⊗ᵍ R A t) := by
  intro A B C f p
  obtain ⟨A', B', C', f', p', u, v, w, h₁, h₂, hv, hw⟩ := h f p
  refine ⟨_, _, _, f.prod f', Ctrl.prod p p', _, _, _,
    wire_stitch r k h₁ ?_, wire_stitch r k h₂ ?_, ?_, ?_⟩
  · exact (frame s).faithful fun _ _ => rfl
  · exact (frame s).faithful fun _ _ => rfl
  · intro t
    rw [act_seq, act_par, act_id, hv]
    exact hL.ten _ _ (Set.mem_univ _)
  · intro t
    rw [act_seq, act_par, act_id, hw]
    exact hL.ten _ _ (Set.mem_univ _)

lemma replay_refl (L : Temps r W) : Replay L (.refl F) L := by
  have i {A B : Reg s} (g : Gate (A ×ₑ B) (A ×ₑ B)) :
      Inter (wire (r.trans (.refl F)) g.up) (wire r g.up)
        (F.id _ ⊠ᵍ F.id _) := by
    simp [Inter, wire, Recode.trans, Recode.refl]
  intro A B C f p
  exact ⟨A, B, C, f, p, _, _, _, i _, i _, fun _ => act_id .., fun _ => act_id ..⟩

lemma replay_nil (hL : IsTemps L Set.univ) :
    Replay L (.nil F) (fun _ _ => 0) := by
  have sub {J : F} (f g : F.unit ▣ F.unit ⟶ᵍ J) : f = g := by
    apply F.faithful
    intro ω a
    apply (F.eval (F.unitor _) ω).injective
      |>.comp (F.eval f⁻¹ᵍ ω).injective
    exact Subsingleton.elim ..
  have q (t) : r.start ▷ᵍ (0 : W F.unit) = L (Reg.unit s) t := by
    rw [act_zero]
    apply dist_eq_zero.mp
    rw [← hL.zero, hL.speed _ (Set.mem_univ _) (Set.mem_univ _)]
    simp
  intro A B C f p
  exact ⟨Reg.unit s, Reg.unit s, Reg.unit s, 0, fun _ _ => Equiv.refl _,
    r.start, r.start, r.start, sub .., sub .., q, q⟩

lemma control_double (hL : IsTemps L Set.univ) :
    Control (W := W) (r := r.trans (Recode.refl F).cons) (fun A t => L A t ⊗ᵍ L A t) :=
  ((replay_refl L).cons hL).control (control_of_isTemps hL)

lemma control_power (hL : IsTemps L Set.univ) (n : ℕ) :
    Control (W := W) (r := r.trans (powRecode F n)) (fun A t => powPt (L A t) n) := by
  apply Replay.control _ (control_of_isTemps hL)
  induction n with
  | zero => exact replay_nil hL
  | succ _ ih => exact ih.cons hL

end OAI.NumberTheory.BSD.C02.Boreal

/-!
# Carrying the climate property through stage extensions
-/

namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G Ent

variable {s : Ent.Scale}

section
variable {F G : Frame} {W : Web F} [CompleteCat W] {V : Web G} {k : Recode F G}
variable {r : Recode (frame s) F} {L : Temps r W}

/-- Images satisfy the temperature rules, provided quantitative control passes. -/
lemma temps_forward (h : IsTemps L Set.univ) (e : CEmb W V k)
    (c : Control (r := r.trans k) (W := V) (fun A t => e.pt (L A t))) :
    IsTemps (r := r.trans k) (W := V) (fun A t => e.pt (L A t)) Set.univ := by
  have ten (A B) (t u) :
      (r.trans k).zip A B ▷ᵍ (e.pt (L A t) ⊗ᵍ e.pt (L B u)) =
        e.pt (r.zip A B ▷ᵍ (L A t ⊗ᵍ L B u)) := by
    rw [e.act, e.ten, Recode.trans_zip, Web.act_seq]
    · exact h.center _ trivial
    · exact h.center _ trivial
    · exact (h.center _ trivial).ten (h.center _ trivial)
  exact {
    zero A := by rw [h.zero, e.zero]
    center A _ ht := e.center (h.center _ ht)
    speed A _ _ ht hu := (e.dist (h.center _ ht) (h.center _ hu)).trans (h.speed _ ht hu)
    act g t ht := by rw [← h.act g ht, e.act _ (h.center _ ht)]; rfl
    ten A B t ht := by rw [ten, h.ten _ _ ht]
    control f _ _ ht hu le := by
      rw [ten, Recode.trans_map, ← e.act, h.control _ ht hu le]
      exact ((h.center _ ht).ten (h.center _ hu)).act _
    ea x f p t _ := c x f p t
  }

end

variable {P : Type} {ν : P → ℝ} {S T : Stage ν} {r : Recode (frame s) S.F}
variable {L : Temps r S.X}

lemma Weather.forward (h : Weather S r L) (a : Step S T)
    (g : Control (r := r.trans a.r) (W := T.X) (fun A t => a.gen.pt (L A t)))
    (l : ∀ v, Control (r := r.trans a.r) (W := T.Y v)
      (fun A t => (a.loc v).pt (S.R v (L A t)))) :
    Weather T (r.trans a.r) (fun A t => a.gen.pt (L A t)) where
  gen := temps_forward h.gen a.gen g
  loc v := by
    have e (A t) : T.R v (a.gen.pt (L A t)) = (a.loc v).pt (S.R v (L A t)) :=
      (a.solar v (h.gen.center _ trivial)).symm
    simp only [e]
    exact temps_forward (h.loc v) (a.loc v) (l v)
  free A t :=
    le_antisymm ((a.height (h.gen.center A trivial)).trans_eq (h.free A t)) (T.h_nonneg _)

end OAI.NumberTheory.BSD.C02.Boreal

/-!
# Preserving quantitative control: spectators and rescaling
-/

namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G AR Ent

variable {s : Ent.Scale} {F : Frame} {W : Web F}
variable {r : Recode (frame s) F} {L : Temps r W}

/-- A point in the spectator extension comes from the original web
after adding an extra spectator. -/
lemma dup_pad {Q A : F} (x : Dup.web W (Q ▣ A)) :
    ∃ (T : F) (y : W ((T ▣ Q) ▣ A)),
      Dup.inject W y = (F.assoc T Q A)⁻¹ᵍ ▷ᵍ (0 ⊗ᵍ x) := by
  obtain ⟨T, a, ha⟩ := Dup.one x
  exact ⟨T, (F.swap _ _ ≫ᵍ (F.assoc T Q A)⁻¹ᵍ) ▷ᵍ a,
    by rw [(Dup.inject W).act, ha.realize, Web.act_seq, Web.act_swap]⟩

lemma Control.dup (h : Control L) :
    Control (r := r) (W := Dup.web W) (fun A t => Dup.inject W (L A t)) := by
  intro A B C Q x f p t
  obtain ⟨T, y, e⟩ := dup_pad x
  let z : Dup.web W T := 0
  rw [← shot_pad _ x _ z, ← shot_pad (Gate.shear f) x _ z, ← e, shot_emb, shot_emb]
  exact h y f p t

lemma Control.scaled (h : Control L) (c : ℝ) :
    Control (r := r) (W := W.scaled c) (fun A t => scalePt c (L A t)) := by
  intro A B C Q x f p t
  change Rescale.factor c * shot r (trigger f p) x.val (L C t) ≤
    16 * (Rescale.factor c * shot r (Gate.shear f) x.val (L B t))
  rw [mul_left_comm 16]
  exact mul_le_mul_of_nonneg_left (h x.val f p t) (Rescale.factor_pos c).le

end OAI.NumberTheory.BSD.C02.Boreal

/-!
# Climates through replication and spectator extension
-/

namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G Ent

variable {s : Ent.Scale} {P : Type} {ν : P → ℝ} {S : Stage ν}
variable {r : Recode (frame s) S.F} {L : Temps r S.X}

section
variable [AR.RescaleAPI.{1}]

lemma Weather.replication (h : Weather S r L) {n : ℕ} (hn : 0 < n) :
    Weather (S.scaled (Real.sqrt n)⁻¹) (r.trans (S.replication hn).r)
      (fun A t => (S.replication hn).gen.pt (L A t)) :=
  h.forward _ ((control_power h.gen n).scaled _)
    (fun v => (control_power (h.loc v) n).scaled _)

open Scene.Double

lemma Weather.double (h : Weather S r L) :
    Weather (S.scaled (Real.sqrt 2)⁻¹) (r.trans (step S).r)
      (fun A t => (step S).gen.pt (L A t)) :=
  h.forward _ ((control_double h.gen).scaled _)
    (fun v => (control_double (h.loc v)).scaled _)

end

private lemma controlAlong {F : Frame} {r r' : Recode (frame s) F}
    {W : Web F} {L : Temps r W} {L' : Temps r' W}
    (h : Control L) (e : r = r') (e' : L ≍ L') : Control L' := by
  cases e
  cases e'
  exact h

open Dup

/-- Spectator extension step on a sufficiently rich frame. -/
def spectator (S : Stage ν) [Rich S.F] : Step S (stage S) where
  r := .refl _
  gen := (inject _).onCenter
  loc _ := (inject _).onCenter
  solar _ _ _ := (R_inject ..).symm
  height _ := (height_inject ..).le

lemma Weather.spectator_step [Rich S.F] (h : Weather S r L) :
    Weather (stage S) (r.trans (spectator S).r)
      (fun A t => (spectator S).gen.pt (L A t)) :=
  h.forward _
    (controlAlong (control_of_isTemps h.gen).dup r.trans_refl.symm HEq.rfl)
    (fun v => controlAlong (control_of_isTemps (h.loc v)).dup r.trans_refl.symm HEq.rfl)

end OAI.NumberTheory.BSD.C02.Boreal
