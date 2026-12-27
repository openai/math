module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Exhibit

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

open Function

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {n : ℕ} [NeZero n]
    {W H : Type} [AddCommGroup W] [AddCommGroup H]

namespace Exhibit

variable (X : A.Exhibit P n W H)

open scoped commutatorElement
open Classical

def candidates (k : (ZMod n)ˣ) (d : W →+ H) (x y : A.ShortMW n) : Set (ZMod n) :=
  {v | k = 1 ∧ ∃ w z, X.proj (d w) = 0 ∧ X.leaf w = x ∧
     X.proj (d z) = 0 ∧ X.leaf z = y ∧ v = X.pair (X.i (d w)) z}

def c (f : GalAbs ℚ) (x y) :=
  let s := X.candidates (cycMod ℚ n f) (X.d f) x y
  if h : s.Nonempty then h.choose else 0

lemma c_lc : IsLocallyConstant X.c := by
  have e := X.continuous_act
  have k := cycModLocallyConstant ℚ n
  rw [IsLocallyConstant.iff_eventually_eq] at e k ⊢
  intro f
  filter_upwards [e f,k f] with a ha hk
  have hd : X.d a = X.d f := AddMonoidHom.ext fun w => X.i_inj (by rw [X.i_d,X.i_d,ha])
  funext x y
  unfold c; rw [hd,hk]

variable {f : GalAbs ℚ} {w z : W}

lemma leaf_rel (hw : X.Flat f w) : X.leaf w ∈ A.relators n f :=
  (X.lift ..).mpr ⟨w,rfl,hw⟩

lemma c_leaf (hf : cycMod ℚ n f = 1) (hw : X.Flat f w) (hz : X.Flat f z) :
    X.c f (X.leaf w) (X.leaf z) = X.pair (X.i (X.d f w)) z := by
  have ne : (X.candidates (cycMod ℚ n f) (X.d f) (X.leaf w) (X.leaf z)).Nonempty :=
    ⟨_,hf,w,z,hw,rfl,hz,rfl,rfl⟩
  obtain ⟨-,a,b,ha,e,hb,k,h⟩ := ne.choose_spec
  simp only [c,_root_.dite_eq_left ne,h]
  rw [← X.char_leaf ⟨_,ha⟩,k,X.char_leaf,X.sym _ hf ha,
    ← X.char_leaf ⟨_,hz⟩,e,X.char_leaf,X.sym _ hf hz]

lemma c_off (x y) (h : cycMod ℚ n f = 1 → x ∈ A.relators n f → y ∉ A.relators n f) :
    X.c f x y = 0 := by
  simp only [c]
  rw [_root_.dite_eq_right]
  rintro ⟨_,hf,a,b,ha,rfl,hb,rfl,-⟩
  exact h hf (X.leaf_rel ha) (X.leaf_rel hb)

lemma c_add {x y z} (hx : x ∈ A.relators n f) (hy : y ∈ A.relators n f) :
    X.c f (x+y) z = X.c f x z + X.c f y z := by
  by_cases h : cycMod ℚ n f = 1 ∧ z ∈ A.relators n f
  · obtain ⟨w,rfl,hw⟩ := (X.lift ..).mp hx
    obtain ⟨v,rfl,hv⟩ := (X.lift ..).mp hy
    obtain ⟨z,rfl,hz⟩ := (X.lift ..).mp h.2
    have he : X.Flat f (w+v) := by rw [Flat,map_add,map_add,hw,hv,add_zero]
    rw [← map_add,X.c_leaf h.1 he hz,X.c_leaf h.1 hw hz,X.c_leaf h.1 hv hz]
    simp
  · have e a : X.c f a z = 0 := X.c_off _ _ (fun hf _ hz => h ⟨hf,hz⟩)
    simp [e]

lemma c_sym (f x y) : X.c f x y = X.c f y x := by
  by_cases h : cycMod ℚ n f = 1 ∧ x ∈ A.relators n f ∧ y ∈ A.relators n f
  · obtain ⟨w,rfl,hw⟩ := (X.lift ..).mp h.2.1
    obtain ⟨z,rfl,hz⟩ := (X.lift ..).mp h.2.2
    rw [X.c_leaf h.1 hw hz,X.c_leaf h.1 hz hw,X.sym _ h.1 hw]
  · exact (X.c_off _ _ (fun a b c => h ⟨a,b,c⟩)).trans (X.c_off _ _ (fun a c b => h ⟨a,b,c⟩)).symm

lemma c_conj (a f x y) :
    X.c (a*f*a⁻¹) x y = (cycMod ℚ n a : ZMod n) * X.c f x y := by
  have k : cycMod ℚ n (a*f*a⁻¹) = cycMod ℚ n f := by simp
  by_cases h : cycMod ℚ n f = 1 ∧ x ∈ A.relators n f ∧ y ∈ A.relators n f
  · obtain ⟨w,rfl,hw⟩ := (X.lift ..).mp h.2.1
    obtain ⟨z,rfl,hz⟩ := (X.lift ..).mp h.2.2
    have e := X.c_leaf (k.trans h.1) (X.flat_conj a hw) (X.flat_conj a hz)
    rw [X.leaf_act,X.leaf_act,X.conj_d,X.multiplier] at e
    rw [e,X.c_leaf h.1 hw hz]
  · rw [X.c_off x y (f := f) (fun s t u => h ⟨s,t,u⟩),mul_zero]
    apply X.c_off
    rw [k,A.relators_conj]
    exact fun s t u => h ⟨s,t,u⟩

/-- Trivial on W modulo the tail iff trivial on parts. -/
lemma flat_iff : (∀ w, X.Flat f w) ↔ A.AgreeParts n f 1 := by
  constructor
  · intro h x z hz
    obtain ⟨w,-,hw⟩ := (X.projects f _ _).mp (A.locMap_mk n _ f rfl hz)
    rw [one_smul, ← sub_eq_zero, ← A.bump_eq n f hz, ← hw, h w]; rfl
  · intro h w
    obtain ⟨x,hx⟩ := Modn.mk_surjective n (X.leaf w)
    obtain ⟨z,hz,e⟩ := (A.locMap_eq_coinMk n f x _).mp ((X.projects ..).mpr ⟨w,hx.symm,rfl⟩)
    apply Subtype.ext
    rw [← e,h x z hz,one_smul,sub_self]; rfl

/-- The corner: d lands in the tail and reads off exactly the row of c there. -/
lemma corner (hf : cycMod ℚ n f = 1) (h : A.AgreeParts n f 1) (w) :
    X.c f (X.leaf w) = X.char ⟨X.d f w,X.flat_iff.mpr h w⟩ := by
  funext y
  obtain ⟨z,rfl⟩ := X.leaf_surj y
  rw [X.c_leaf hf (X.flat_iff.mpr h w) (X.flat_iff.mpr h z), X.char_leaf]

lemma corner_eq_iff {g} (hf : cycMod ℚ n f = 1) (h : A.AgreeParts n f 1)
    (hg : cycMod ℚ n g = 1) (k : A.AgreeParts n g 1) :
    X.c f (X.leaf w) = X.c g (X.leaf z) ↔ X.d f w = X.d g z := by
  rw [X.corner hf h,X.corner hg k,DFunLike.coe_fn_eq,X.char_bijective.injective.eq_iff,
    Subtype.mk.injEq]

/-- Centrality with respect to any f of multiplier one, on the nose on W;
the displacement action adds as for the corner matrices. -/
lemma central {a} (hf : cycMod ℚ n f = 1)
    (ha : cycMod ℚ n a = 1) (h : A.AgreeParts n a 1) :
    X.d (a*f) = X.d f + X.d a ∧ X.d (f*a) = X.d f + X.d a := by
  refine ⟨AddMonoidHom.ext fun w => ?_,
    AddMonoidHom.ext fun w => X.flat_mul_d hf (X.flat_iff.mpr h w)⟩
  have t : X.d a (X.act f w) = X.d a w :=
    (X.corner_eq_iff ha h ha h).mp (by rw [X.leaf_act])
  apply X.i_inj
  rw [AddMonoidHom.add_apply,map_add,← t,X.i_d,X.i_d,X.i_d,X.act_mul]
  abel

def profile : A.LiftProfile P n where
  c := X.c
  locallyConstant := X.c_lc
  symm := X.c_sym
  add_left := X.c_add
  conj := X.c_conj
  slide := by
    intro f a hf ha h x y hx hy
    have e {g} (hg : cycMod ℚ n g = 1) (hd : X.d g = X.d f + X.d a) :
        X.c g x y = X.c f x y + X.c a x y := by
      obtain ⟨w,rfl,hw⟩ := (X.lift ..).mp hx
      obtain ⟨z,rfl,hz⟩ := (X.lift ..).mp hy
      have t := X.flat_iff.mpr h
      have u {v} (k : X.Flat f v) : X.Flat g v := by
        rw [Flat,hd,AddMonoidHom.add_apply,map_add,k,t v,add_zero]
      rw [X.c_leaf hg (u hw) (u hz), X.c_leaf hf hw hz, X.c_leaf ha (t w) (t z),
        hd,AddMonoidHom.add_apply,map_add,map_add,AddMonoidHom.add_apply]
    obtain ⟨l,r⟩ := X.central hf ha h
    exact ⟨e (by simp [ha,hf]) l,e (by simp [ha,hf]) r⟩
  comm a b ha hb := by
    have k : cycMod ℚ n ⁅a.val,b.val⁆ = 1 := by simp [commutatorElement_def]
    have t := X.flat_comm a b ha hb
    refine ⟨X.flat_iff.mp t, ?_⟩
    intro x y
    obtain ⟨w,rfl⟩ := X.leaf_surj x
    obtain ⟨z,rfl⟩ := X.leaf_surj y
    rw [X.c_leaf k (t w) (t z), X.comm a b ha hb]

def rest (f : GalAbs ℚ) : X.proj.ker →+ (A.relators n f →+ ZMod n) :=
  AddMonoidHom.mk' (fun t => (X.char t).comp (A.relators n f).subtype.toAddMonoidHom)
    (by intros; rw [map_add]; rfl)

lemma rest_surj (f : GalAbs ℚ) : Surjective (X.rest f) := by
  intro l
  obtain ⟨s,rfl⟩ := cyclic.extend (killed _) (A.relators n f).subtype.toAddMonoidHom Subtype.val_injective l
  obtain ⟨t,rfl⟩ := X.char_bijective.surjective s
  exact ⟨t,rfl⟩

private lemma factor_eP (l : A.Short n →+ ZMod n) : ∃ h, ∀ v, P.eP n (X.proj h) v = l v := by
  let e := AddMonoidHom.mk' (fun v => (P.eP n v).toAddMonoidHom)
    (fun _ _ => by rw [map_add]; rfl)
  have := finite_hom (n := n) (A.Short n)
  have he : Bijective e := by
    rw [Nat.bijective_iff_injective_and_card,cyclic.card_hom (killed _),injective_iff_map_eq_zero]
    exact ⟨fun v hv => X.middle_good.1 _ (DFunLike.congr_fun hv),rfl⟩
  obtain ⟨v,rfl⟩ := he.surjective l
  obtain ⟨h,rfl⟩ := X.proj_surj v
  exact ⟨h,fun _ => rfl⟩

variable (hf : cycMod ℚ n f = 1)

include hf in
/-- Finite Tate calculation: the annihilator in the tail is
precisely the displacements coming from H (over invariant V). -/
lemma rest_zero (t : X.proj.ker) :
    X.rest f t = 0 ↔ ∃ h, X.d f (X.i h) = t.val := by
  constructor
  · intro e
    have hh (w) (hw : X.Flat f w) : X.pair (X.i t) w = 0 := by
      rw [← X.char_leaf t]
      exact DFunLike.congr_fun e ⟨_,X.leaf_rel hw⟩
    obtain ⟨l,hl⟩ := cyclic.factor (killed _) (X.proj.comp (X.d f)) (X.pair (X.i t)) (fun w => hh w)
    obtain ⟨h,he⟩ := X.factor_eP l
    refine ⟨-h,X.i_inj (X.perfect (AddMonoidHom.ext fun v => ?_))⟩
    obtain ⟨w,rfl⟩ := X.act_surj f v
    calc
      _ = X.pair (X.i h) (X.i (X.d f w)) := by
        simp [X.i_d,X.multiplier,hf]
      _ = X.pair (X.i t) w := by
        rw [X.middle,he]
        exact DFunLike.congr_fun hl w
      _ = _ := by rw [← X.char_leaf t,← X.char_leaf t,X.leaf_act]

  · rintro ⟨h,hh⟩
    ext ⟨x,hx⟩
    obtain ⟨w,rfl,hw⟩ := (X.lift ..).mp hx
    change X.char t (X.leaf w) = 0
    rw [X.char_leaf, ← hh, ← X.sym _ hf hw, X.middle,hw,map_zero]
    rfl

def form (f : GalAbs ℚ) : A.relators n f →+ A.relators n f →+ ZMod n :=
  AddMonoidHom.mk' (fun x => (X.profile.form f x).toAddMonoidHom)
    (by intros; rw [map_add]; rfl)

lemma surjective_form : Surjective (X.form f) ↔ X.profile.Nondegenerate f := by
  have := finite_hom (n := n) (A.relators n f)
  have e : Injective (X.form f) ↔ Surjective (X.form f) := by
    have : (Injective (X.form f) ∧ _) ↔ (Surjective (X.form f) ∧ _) :=
      (Nat.bijective_iff_injective_and_card _).symm.trans (Nat.bijective_iff_surjective_and_card _)
    simpa [cyclic.card_hom (killed _)] using this
  rw [← e,
      injective_iff_map_eq_zero]
  exact ⟨fun h x hx e => congrArg Subtype.val (h ⟨x,hx⟩ (AddMonoidHom.ext (fun y => e y y.property))),
    fun h x e => Subtype.ext (h _ x.property (fun y hy => DFunLike.congr_fun e ⟨y,hy⟩))⟩

include hf

lemma rest_d (hw : X.Flat f w) :
    X.rest f ⟨X.d f w,hw⟩ = X.form f ⟨X.leaf w,X.leaf_rel hw⟩ := by
  ext ⟨y,hy⟩
  obtain ⟨z,rfl,hz⟩ := (X.lift ..).mp hy
  exact (X.char_leaf ⟨_,hw⟩ z).trans (X.c_leaf hf hw hz).symm

/-- On cokernels, the map from coker(form) into coker(d)
via lifting along rest has trivial kernel. -/
lemma tail_pin (t : X.proj.ker) :
    t.val ∈ (X.d f).range ↔ X.rest f t ∈ (X.form f).range := by
  constructor
  · rcases t with ⟨t,h⟩
    change t ∈ _ → _
    rintro ⟨w,rfl⟩
    exact ⟨_,(X.rest_d hf h).symm⟩
  · rintro ⟨⟨x,hx⟩,e⟩
    obtain ⟨w,rfl,h⟩ := (X.lift ..).mp hx
    obtain ⟨v,hv⟩ := (X.rest_zero hf (t - ⟨_,h⟩)).mp (by rw [map_sub,X.rest_d hf h,e,sub_self])
    exact ⟨X.i v + w,(map_add ..).trans (by rw [hv]; exact sub_add_cancel ..)⟩

omit hf in
lemma range_proj (v) :
    v ∈ (X.proj.comp (X.d f)).range ↔
      A.coinMk n _ v ∈ (A.locMap n _ f rfl).range := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,(X.projects ..).mpr ⟨w,rfl,rfl⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨w,-,h⟩ := (X.projects ..).mp hx
    exact ⟨w,h⟩

lemma wins_iff : X.profile.Wins f ↔ Surjective (X.d f) := by
  rw [LiftProfile.Wins,← X.surjective_form]
  constructor
  · rintro ⟨hl,hs⟩ h
    obtain ⟨w,hw⟩ := (X.range_proj _).mpr (hl (A.coinMk n _ (X.proj h)))
    let t : X.proj.ker := ⟨h-X.d f w,AddMonoidHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr hw.symm)⟩
    obtain ⟨v,hv⟩ := (X.tail_pin hf t).mpr (hs _)
    exact ⟨v+w,(map_add ..).trans (by rw [hv]; exact sub_add_cancel ..)⟩
  · intro hd
    constructor
    · intro c
      obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective _ c
      exact (X.range_proj v).mp ((X.proj_surj.comp hd) _)
    · intro l
      obtain ⟨t,rfl⟩ := X.rest_surj _ l
      exact (X.tail_pin hf t).mp (hd t)

end Exhibit
end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
