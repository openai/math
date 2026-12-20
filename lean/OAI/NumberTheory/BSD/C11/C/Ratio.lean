module
public import OAI.NumberTheory.BSD.C06.Lex.Defs
public import OAI.NumberTheory.BSD.AG.VB.Twist

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.LexMod

open AG ShaFiniteness Stage Function

variable {S : LexChart} {C : Stage}

structure RegularUnit (F : LexMod S C) (L : Line S.X) (d : Val S.X) : Prop where
  isSection : L.Section d
  bijective (V : VB S.X) : Bijective (F.hom (isSection.act V))

variable {F : LexMod S C}
variable {L M : Line S.X} {d n d' n' : Val S.X}

namespace RegularUnit

private lemma iso (F : LexMod S C) {U V : VB S.X} (e : U ≃ᵥ V) :
    Bijective (F.hom e.hom) := by
  have hl : LeftInverse (F.hom e.inv) (F.hom e.hom) := fun x => by
    rw [← Obj.Hom.comp_apply, ← hom_comp, e.inv_hom, hom_id]; rfl
  have hr : RightInverse (F.hom e.inv) (F.hom e.hom) := fun x => by
    rw [← Obj.Hom.comp_apply, ← hom_comp, e.hom_inv, hom_id]; rfl
  exact ⟨hl.injective, hr.surjective⟩

lemma one (F : LexMod S C) : F.RegularUnit 0 1 where
  isSection := .one
  bijective V := by rw [Line.Section.one_act]; exact iso F V.isoTwistZero.symm

lemma mul (h : F.RegularUnit L d) (h' : F.RegularUnit M d') :
    F.RegularUnit (L + M) (d * d') where
  isSection := h.isSection.mul h'.isSection
  bijective V := by
    rw [h.isSection.mul_act h'.isSection, hom_comp, hom_comp]
    exact (iso F _).comp ((h'.bijective _).comp (h.bijective _))

lemma pow (h : F.RegularUnit L d) (m : ℕ) : F.RegularUnit (m • L) (d ^ m) := by
  induction m with
  | zero => rw [zero_smul, pow_zero]; exact one F
  | succ m ih => rw [succ_nsmul, pow_succ]; exact ih.mul h

private lemma mul_bij (h : F.RegularUnit (L + M) (d * d'))
    (hd : L.Section d) (hd' : M.Section d') (V : VB S.X) :
    Bijective (F.hom (hd'.act _) ∘ F.hom (hd.act V)) := by
  have hv := h.bijective V
  rw [hd.mul_act hd', hom_comp, hom_comp] at hv
  exact ((iso F _).of_comp_iff' _).mp hv

lemma of_mul (h : F.RegularUnit (L + M) (d * d')) (hd : L.Section d) (hd' : M.Section d') :
    F.RegularUnit L d where
  isSection := hd
  bijective V := by
    have h' : F.RegularUnit (M + L) (d' * d) := by rwa [add_comm, mul_comm]
    refine ⟨(h.mul_bij hd hd' V).injective.of_comp, fun x => ?_⟩
    obtain ⟨y, hy⟩ := (h.mul_bij hd hd' V).surjective (F.hom (hd'.act _) x)
    exact ⟨y, (h'.mul_bij hd' hd _).injective.of_comp hy⟩

lemma of_isUnit (hd : L.Section d) (hu : IsUnit d) : F.RegularUnit L d := by
  obtain ⟨u, rfl⟩ := hu
  exact of_mul (by rw [add_neg_cancel, Units.mul_inv]; exact one F) hd hd.inv_unit

lemma shift (h : F.RegularUnit (M - L) d) (V : VB S.X) :
    Bijective (F.hom (h.isSection.shift V)) := by
  rw [Line.Section.shift, hom_comp]
  exact (iso F _).comp (h.bijective _)

def actIso (h : F.RegularUnit L d) (V : VB S.X) :
    F.on V ≅ₒ F.on (V.twist L) :=
  ⟨_, h.bijective V⟩

end RegularUnit

open Classical in
/-- Operator defined by a ratio, defaulting to zero when no suitable line exists. -/
def ratio (F : LexMod S C) (n d : Val S.X) (V : VB S.X) : (F.on V).End :=
  if h : ∃ L : Line S.X, F.RegularUnit L d ∧ L.Section n then
    (h.choose_spec.1.actIso V).symm.hom.comp (F.hom (h.choose_spec.2.act V))
  else 0

namespace RegularUnit

variable {V : VB S.X}

private structure EqAt (L : Line S.X) (n d : Val S.X) (e : (F.on V).End) : Prop where
  num : L.Section n
  den : L.Section d
  eqn : (F.hom (den.act V)).comp e = F.hom (num.act V)

private lemma EqAt.mul {e : (F.on V).End} (he : EqAt L n d e) (hs : M.Section d') :
    EqAt (L + M) (n * d') (d * d') e where
  num := he.num.mul hs
  den := he.den.mul hs
  eqn := by
    rw [he.den.mul_act hs, he.num.mul_act hs]
    simp only [hom_comp, Obj.Hom.assoc, he.eqn]

private lemma EqAt.mul' {e : (F.on V).End} (he : EqAt L n d e) (hs : M.Section d') :
    EqAt (M + L) (d' * n) (d' * d) e := by
  rw [add_comm, mul_comm _ n, mul_comm _ d]
  exact he.mul hs

private lemma unique (hd : F.RegularUnit L d) {e e' : (F.on V).End}
    (he : EqAt L n d e) (he' : EqAt L n d e') : e = e' := by
  ext x
  exact (hd.bijective V).injective (DFunLike.congr_fun (he.eqn.trans he'.eqn.symm) x)

private lemma unique_cross (hd : F.RegularUnit L d) (hd' : F.RegularUnit M d')
    {e e' : (F.on V).End} (he : EqAt L n d e) (he' : EqAt M n' d' e')
    (eq : n * d' = n' * d) : e = e' := by
  refine (hd.mul hd').unique (he.mul he'.den) ?_
  rw [eq, mul_comm _ d]
  exact he'.mul' he.den

private lemma at_inv (hd : F.RegularUnit L d) (hn : L.Section n) (V : VB S.X) :
    EqAt L n d ((hd.actIso V).symm.hom.comp (F.hom (hn.act V))) where
  num := hn
  den := hd.isSection
  eqn := by
    ext x
    exact (hd.actIso V).apply_symm_apply _

/-- Computation using an inverse map. -/
lemma ratio_def (hd : F.RegularUnit L d) (hn : L.Section n) (V : VB S.X) :
    F.ratio n d V = (hd.actIso V).symm.hom.comp (F.hom (hn.act V)) := by
  have h : ∃ L, F.RegularUnit L d ∧ L.Section n := ⟨_, hd, hn⟩
  rw [ratio, dite_eq_left h]
  exact unique_cross h.choose_spec.1 hd (at_inv ..) (at_inv ..) rfl

private lemma at_ratio (hd : F.RegularUnit L d) (hn : L.Section n) (V : VB S.X) :
    EqAt L n d (F.ratio n d V) := by
  rw [hd.ratio_def hn]
  exact at_inv ..

lemma comp_ratio (hd : F.RegularUnit L d) (hn : L.Section n) (V : VB S.X) :
    (F.hom (hd.isSection.act V)).comp (F.ratio n d V) = F.hom (hn.act V) :=
  (hd.at_ratio hn V).eqn

lemma comp_ratio_apply (hd : F.RegularUnit L d) (hn : L.Section n)
    (V : VB S.X) (x : F.on V) :
    F.hom (hd.isSection.act V) (F.ratio n d V x) = F.hom (hn.act V) x :=
  DFunLike.congr_fun (hd.comp_ratio hn V) x

lemma eq_ratio (hd : F.RegularUnit L d) (hn : L.Section n)
    (V : VB S.X) (e : (F.on V).End) :
    e = F.ratio n d V ↔ (F.hom (hd.isSection.act V)).comp e = F.hom (hn.act V) :=
  ⟨fun h => h.symm ▸ hd.comp_ratio hn V, fun h =>
    hd.unique ⟨_, _, h⟩ (hd.at_ratio hn V)⟩

lemma ratio_eq (hd : F.RegularUnit L d) (hn : L.Section n)
    (hd' : F.RegularUnit M d') (hn' : M.Section n') (eq : n * d' = n' * d)
    (V : VB S.X) :
    F.ratio n d V = F.ratio n' d' V :=
  hd.unique_cross hd' (hd.at_ratio hn V) (hd'.at_ratio hn' V) eq

lemma ratio_self (hd : F.RegularUnit L d) (V : VB S.X) :
    F.ratio d d V = 1 :=
  ((hd.eq_ratio hd.isSection V 1).mpr (by rfl)).symm

lemma ratio_add (hd : F.RegularUnit L d) (hn : L.Section n) (hn' : L.Section n')
    (V : VB S.X) :
    F.ratio (n + n') d V = F.ratio n d V + F.ratio n' d V := by
  refine ((hd.eq_ratio (hn.add hn') V _).mpr ?_).symm
  rw [Obj.Hom.comp_add, hd.comp_ratio hn, hd.comp_ratio hn',
    hn.add_act hn', hom_add]

lemma ratio_zero (hd : F.RegularUnit L d) (V : VB S.X) : F.ratio 0 d V = 0 := by
  simpa using hd.ratio_add L.section_zero L.section_zero V

lemma ratio_sub (hd : F.RegularUnit L d) (hn : L.Section n) (hn' : L.Section n')
    (V : VB S.X) :
    F.ratio (n - n') d V = F.ratio n d V - F.ratio n' d V := by
  rw [eq_sub_iff_add_eq, ← hd.ratio_add (hn.sub hn') hn', sub_add_cancel]

lemma ratio_mul (hd : F.RegularUnit L d) (hn : L.Section n)
    (hd' : F.RegularUnit M d') (hn' : M.Section n') (V : VB S.X) :
    F.ratio (n * n') (d * d') V = F.ratio n d V * F.ratio n' d' V := by
  refine (((hd.mul hd').eq_ratio (hn.mul hn') V _).mpr ?_).symm
  change Obj.Hom.comp _ ((F.ratio n d V).comp (F.ratio n' d' V)) = _
  rw [← Obj.Hom.assoc, ((hd.at_ratio hn V).mul hd'.isSection).eqn]
  exact ((hd'.at_ratio hn' V).mul' hn).eqn

lemma ratio_pow (hd : F.RegularUnit L d) (hn : L.Section n) (m : ℕ) (V : VB S.X) :
    F.ratio (n ^ m) (d ^ m) V = F.ratio n d V ^ m := by
  induction m with
  | zero => simpa using (one F).ratio_self V
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_succ, (hd.pow m).ratio_mul (hn.pow m) hd hn, ih]

lemma ratio_isUnit (hd : F.RegularUnit L d) (hn : F.RegularUnit L n) (V : VB S.X) :
    IsUnit (F.ratio n d V) := by
  refine ⟨⟨F.ratio n d V, F.ratio d n V, ?_, ?_⟩, rfl⟩
  · rw [← hd.ratio_mul hn.isSection hn hd.isSection, mul_comm n]
    exact (hd.mul hn).ratio_self V
  · rw [← hn.ratio_mul hd.isSection hd hn.isSection, mul_comm d]
    exact (hn.mul hd).ratio_self V

/-- Converse if a ratio gives units on all twists. -/
lemma of_ratio (hd : F.RegularUnit L d) (hn : L.Section n)
    (h : ∀ V : VB S.X, Bijective (F.ratio n d V)) :
    F.RegularUnit L n where
  isSection := hn
  bijective V := by
    rw [← hd.comp_ratio hn]
    exact (hd.bijective V).comp (h V)

private lemma naturality (hd : F.RegularUnit L d) (hn : L.Section n)
    {U V : VB S.X} (f : U ⟶ᵥ V) :
    (F.ratio n d V).comp (F.hom f) = (F.hom f).comp (F.ratio n d U) := by
  have square (s) (hs : L.Section s) (x) :
      F.hom (hs.act _) (F.hom f x) = F.hom (f.twist L) (F.hom (hs.act _) x) := by
    rw [← Obj.Hom.comp_apply, ← hom_comp, ← hs.act_naturality, hom_comp]; rfl
  ext x
  apply (hd.bijective V).injective
  rw [Obj.Hom.comp_apply, Obj.Hom.comp_apply, hd.comp_ratio_apply hn,
    square, square _ hd.isSection, hd.comp_ratio_apply hn]

lemma naturality_hom {G : LexMod S C} (hd : F.RegularUnit L d) (hn : L.Section n)
    (hd' : G.RegularUnit L d) (e : F.Hom G) (V : VB S.X) :
    (e.on V).comp (F.ratio n d V) = (G.ratio n d V).comp (e.on V) := by
  have nat (s) (hs : L.Section s) (x) :
      G.hom (hs.act _) (e.on V x) = e.on _ (F.hom (hs.act _) x) :=
    (e.naturality_apply (.ofVB V) (.ofVB (V.twist L)) (hs.act V) x).symm
  ext x
  apply (hd'.bijective V).injective
  rw [Obj.Hom.comp_apply, Obj.Hom.comp_apply, hd'.comp_ratio_apply hn,
    nat, hd.comp_ratio_apply hn, nat]

lemma ratio_smul {K : Type} [CommRing K] [Over K S.X] {k : C.Scalars K}
    (hd : F.RegularUnit L d) (hn : L.Section n) (hl : F.IsLinear k)
    (a : K) (V : VB S.X) :
    F.ratio (a • n) d V = k.map _ a * F.ratio n d V := by
  refine ((hd.eq_ratio (hn.smul a) V _).mpr ?_).symm
  change Obj.Hom.comp _ ((k.map _ a).comp _) = _
  rw [← Obj.Hom.assoc, k.comm, Obj.Hom.assoc, hd.comp_ratio hn, hn.smul_act]
  exact (hl.map_smul (.ofVB V) (.ofVB _) a _).symm

end RegularUnit

lemma ratio_naturality (F : LexMod S C) (n d : Val S.X)
    {U V : VB S.X} (f : U ⟶ᵥ V) :
    (F.ratio n d V).comp (F.hom f) = (F.hom f).comp (F.ratio n d U) := by
  by_cases h : ∃ L, F.RegularUnit L d ∧ L.Section n
  · exact h.choose_spec.1.naturality h.choose_spec.2 f
  · simp [ratio, h]

lemma ratio_naturality_apply (F : LexMod S C) (n d : Val S.X)
    {U V : VB S.X} (f : U ⟶ᵥ V) (x : F.on U) :
    F.ratio n d V (F.hom f x) = F.hom f (F.ratio n d U x) :=
  DFunLike.congr_fun (F.ratio_naturality n d f) x

lemma ratio_commute (F : LexMod S C) (n d n' d' : Val S.X) (V : VB S.X) :
    Commute (F.ratio n d V) (F.ratio n' d' V) := by
  by_cases h : ∃ L, F.RegularUnit L d ∧ L.Section n
  · obtain ⟨L, hd, hn⟩ := h
    ext x
    apply (hd.bijective V).injective
    change F.hom _ (F.ratio n d V (F.ratio n' d' V x)) =
      F.hom _ (F.ratio n' d' V (F.ratio n d V x))
    rw [hd.comp_ratio_apply hn, ← ratio_naturality_apply, ← ratio_naturality_apply,
      hd.comp_ratio_apply hn]
  · rw [ratio, dite_eq_right h]
    exact Commute.zero_left _

namespace RegularUnit

lemma line_hom_eq {X : Space} {L M : Line X} {d : Val X} (hs : (M - L).Section d) :
    Line.hom hs =
      (VB.isoLineTwist' (add_sub_cancel L M)).hom.comp (hs.act _) := by
  apply VB.Hom.mat_injective
  rw [Line.hom_mat, VB.Hom.comp_mat, Line.Section.act_mat]
  -- isomorphism has identity fibers
  have hm : (VB.isoLineTwist' (add_sub_cancel L M)).hom.mat =
      (1 : Matrix Unit Unit (Val X)) := by
    apply VB.mat_ext
    intro p
    rw [VB.Hom.mat_eval, VB.isoLineTwist'_hom_fiber]
    change LinearMap.toMatrix' (LinearMap.id : (Unit → p.R) →ₗ[p.R] (Unit → p.R)) = _
    simp
  rw [hm]
  change _ = (1 : Matrix Unit Unit (Val X)) * (d • (1 : Matrix Unit Unit (Val X)))
  rw [one_mul]
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  simp [Line.m₁]

lemma line_bijective (hd : F.RegularUnit (M - L) d) :
    Bijective (F.hom (Line.hom hd.isSection)) := by
  rw [line_hom_eq, hom_comp]
  exact (iso F _).comp (hd.bijective _)

lemma line_comp_ratio (hd : F.RegularUnit (M - L) d) (hn : (M - L).Section n) :
    (F.hom (Line.hom hd.isSection)).comp (F.ratio n d L.vb) = F.hom (Line.hom hn) := by
  rw [line_hom_eq, line_hom_eq, hom_comp, Obj.Hom.assoc, hd.comp_ratio hn, hom_comp]

lemma ratio_comp_line (hd : F.RegularUnit (M - L) d) (hn : (M - L).Section n) :
    (F.ratio n d M.vb).comp (F.hom (Line.hom hd.isSection)) = F.hom (Line.hom hn) := by
  rw [ratio_naturality]
  exact hd.line_comp_ratio hn

end RegularUnit

end OAI.NumberTheory.BSD.LexMod
