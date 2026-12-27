module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.AtlanticCat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth
open Filter
namespace BSD.P4.Atlantic

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C] {V : Type}


open Wide Laurent

variable {o : V} {h : V → ℝ} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]
    {A B D : Atlantic o h T P} {s : Finset V} {a b c : Pole V}


namespace Hom

variable {f f' : A ⟶ B} {g : B ⟶ D} {v : V} {t : Finset V}

/-- Closed-place allowances. Only use when o ∈ s. -/
def AllowsOff (f : A ⟶ B) (s : Finset V) (a b : Pole V) : Prop :=
  ∀ ⦃v⦄, v ∉ s → ∀ hv, (f.finiteMap v hv).Allows (-a v) (-b v)

namespace AllowsOff

lemma get (e : f.AllowsOff s a b) (hs : o ∈ s) (hv : v ∉ s) :
    (f.finiteMap v (ne_of_mem_of_not_mem hs hv).symm).Allows (-a v) (-b v) :=
  e hv _

lemma id (A : Atlantic o h T P) (e : Covers s b a) :
    AllowsOff (𝟙 A) s a b :=
  fun _ hv _ => .id _ (neg_le_neg (e hv))

lemma comp (e : f.AllowsOff s a b) (d : g.AllowsOff s b c) :
    AllowsOff (f ≫ g) s a c :=
  fun _ hv p => (e hv p).comp (d hv p)

lemma mono (e : f.AllowsOff s a b) {a' b'} (x : Covers s a a') (y : Covers s b' b) :
    f.AllowsOff s a' b' :=
  fun _ hv p => (e hv p).mono (neg_le_neg (x hv)) (neg_le_neg (y hv))

lemma subset (e : f.AllowsOff s a b) (g : s ⊆ t) : f.AllowsOff t a b :=
  fun _ hv => e (fun x => hv (g x))

lemma zero : AllowsOff (0 : A ⟶ B) s a b :=
  fun _ _ _ => .zero ..

lemma add (e : f.AllowsOff s a b) (e' : f'.AllowsOff s a b) :
    AllowsOff (f+f') s a b :=
  fun _ hv p => (e hv p).add (e' hv p)

lemma neg (e : f.AllowsOff s a b) :
    AllowsOff (-f) s a b :=
  fun _ hv p => (e hv p).neg

lemma sub (e : f.AllowsOff s a b) (e' : f'.AllowsOff s a b) :
    AllowsOff (f-f') s a b :=
  fun _ hv p => (e hv p).sub (e' hv p)

lemma sum {I : Type*} (m : Finset I) {f : I → (A ⟶ B)}
    (e : ∀ i ∈ m, (f i).AllowsOff s a b) :
    AllowsOff (∑ i ∈ m, f i) s a b := by
  classical
  induction m using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i m hi ih =>
    rw [Finset.sum_insert hi]
    exact (e i (by simp)).add (ih (fun j hj => e j (by simp [hj])))

end AllowsOff

lemma eventually_allow (f : A ⟶ B) (a b : Pole V) :
    ∀ᶠ v in cofinite, ∀ hv, (f.finiteMap v hv).Allows (-a v) (-b v) := by
  filter_upwards [f.almost, a.support.finite_toSet.compl_mem_cofinite,
    b.support.finite_toSet.compl_mem_cofinite] with v e p q
  simpa [Finsupp.notMem_support_iff.mp p,Finsupp.notMem_support_iff.mp q]

lemma eventually_allowsOff (f : A ⟶ B) (a b : Pole V) :
    ∀ᶠ s in atTop, f.AllowsOff s a b := by
  let bad := (eventually_cofinite.mp (f.eventually_allow a b))
  filter_upwards [eventually_ge_atTop bad.toFinset] with s hs v e
  exact by_contra fun h => e (hs (bad.mem_toFinset.mpr h))

lemma exists_target (f : A ⟶ B) (a : Pole V) :
    ∃ b, f.AllowsOff s a b := by
  classical
  obtain ⟨t,g⟩ := (f.eventually_allowsOff a 0).exists
  have p (v : V) : ∃ x, ∀ hv, (f.finiteMap v hv).Allows (-a v) (-x) := by
    by_cases hv : v = o
    · exact ⟨0, fun e => (e hv).elim⟩
    · obtain ⟨x,hx⟩ := (f.finiteMap v hv).low (-a v)
      exact ⟨-x, fun _ => by simpa⟩
  choose k hk using p
  refine ⟨patch t 0 (fun v => k v), fun v _ hv => ?_⟩
  by_cases e : v ∈ t
  · rw [patch_mem _ _ _ e]; exact hk _ _
  · rw [patch_notMem _ _ _ e]; exact g e hv

lemma exists_source (f : A ⟶ B) (b : Pole V) :
    ∃ a, f.AllowsOff s a b := by
  classical
  obtain ⟨t,g⟩ := (f.eventually_allowsOff 0 b).exists
  have p (v : V) : ∃ x, ∀ hv, (f.finiteMap v hv).Allows (-x) (-b v) := by
    by_cases hv : v = o
    · exact ⟨0, fun e => (e hv).elim⟩
    · obtain ⟨x,hx⟩ := (f.finiteMap v hv).high (-b v)
      exact ⟨-x, fun _ => by simpa⟩
  choose k hk using p
  refine ⟨patch t 0 (fun v => k v), fun v _ hv => ?_⟩
  by_cases e : v ∈ t
  · rw [patch_mem _ _ _ e]; exact hk _ _
  · rw [patch_notMem _ _ _ e]; exact g e hv


variable (s a b) (hs : o ∈ s)

def actΓ (f : A ⟶ B) (s : Finset V) (a b : Pole V) (hs : o ∈ s) :
    A.Γ s a hs ⟶ B.Γ s b hs :=
  A.incl s a hs ≫ f.locals s ≫ B.ret s b hs

def actY (f : A ⟶ B) (s : Finset V) (a b : Pole V) (hs : o ∈ s) :
    A.Y s a hs ⟶ B.Y s b hs :=
  A.sec s a hs ≫ f.locals s ≫ B.proj s b hs


@[simp] lemma actΓ_id : (𝟙 A : A ⟶ A).actΓ s a a hs = 𝟙 _ := by simp [actΓ]

@[simp] lemma actΓ_zero :
    (0 : A ⟶ B).actΓ s a b hs = 0 := by simp [actΓ]

lemma actΓ_add (f f' : A ⟶ B) :
    (f+f').actΓ s a b hs = f.actΓ s a b hs + f'.actΓ s a b hs := by
  simp only [actΓ, locals_add, Preadditive.add_comp, Preadditive.comp_add]

lemma actΓ_neg (f : A ⟶ B) :
    (-f).actΓ s a b hs = -f.actΓ s a b hs := by simp [actΓ, locals_neg]

lemma actΓ_sub (f f' : A ⟶ B) :
    (f-f').actΓ s a b hs = f.actΓ s a b hs - f'.actΓ s a b hs := by
  simp only [sub_eq_add_neg, actΓ_add,actΓ_neg]

@[simp] lemma actY_id : (𝟙 A : A ⟶ A).actY s a a hs = 𝟙 _ := by simp [actY]

@[simp] lemma actY_zero :
    (0 : A ⟶ B).actY s a b hs = 0 := by simp [actY]

lemma actY_add (f f' : A ⟶ B) :
    (f+f').actY s a b hs = f.actY s a b hs + f'.actY s a b hs := by
  simp only [actY, locals_add, Preadditive.add_comp, Preadditive.comp_add]

lemma actY_neg (f : A ⟶ B) :
    (-f).actY s a b hs = -f.actY s a b hs := by simp [actY, locals_neg]

lemma actY_sub (f f' : A ⟶ B) :
    (f-f').actY s a b hs = f.actY s a b hs - f'.actY s a b hs := by
  simp only [sub_eq_add_neg, actY_add,actY_neg]

def actΓAddHom : (A ⟶ B) →+ (A.Γ s a hs ⟶ B.Γ s b hs) where
  toFun f := f.actΓ s a b hs
  map_zero' := actΓ_zero ..
  map_add' _ _ := actΓ_add ..

lemma actΓ_sum {I : Type*} (m : Finset I) (f : I → (A ⟶ B)) :
    (∑ i ∈ m, f i).actΓ s a b hs = ∑ i ∈ m, (f i).actΓ s a b hs :=
  map_sum (actΓAddHom ..) _ _

def actYAddHom : (A ⟶ B) →+ (A.Y s a hs ⟶ B.Y s b hs) where
  toFun f := f.actY s a b hs
  map_zero' := actY_zero ..
  map_add' _ _ := actY_add ..

lemma actY_sum {I : Type*} (m : Finset I) (f : I → (A ⟶ B)) :
    (∑ i ∈ m, f i).actY s a b hs = ∑ i ∈ m, (f i).actY s a b hs :=
  map_sum (actYAddHom ..) _ _

variable {s a b}

@[reassoc] lemma actΓ_incl_of (e : Preserves f.localMap s a b hs) :
    f.actΓ s a b hs ≫ B.incl s b hs = A.incl s a hs ≫ f.locals s :=
  e.factor_i

@[reassoc] lemma proj_actY_of (e : Preserves f.localMap s a b hs) :
    A.proj s a hs ≫ f.actY s a b hs = f.locals s ≫ B.proj s b hs :=
  e.factor_p

@[reassoc] lemma actΓ_exp_of (e : Preserves f.localMap s a b hs) (v : s) :
    f.actΓ s a b hs ≫ B.exp s b hs v = A.exp s a hs v ≫ f.localMap v := by
  rw [← B.incl_σπ, actΓ_incl_of_assoc hs e,locals_σπ,A.incl_σπ_assoc]

section
variable (f) (hv : v ≠ o) {k l k' l' : ℤ}

lemma finite_allows :
    (f.finiteMap v hv).Allows k l ↔ (f.localMap v).mat.Allows k l := by
  rw [f.match_local v hv]
  exact (Band.Hom.laurent_allows ..).symm

variable [T.AllObj] [T.AllMap]
    (u : (f.finiteMap v hv).Allows k k') (w : (f.finiteMap v hv).Allows l l')

@[reassoc] lemma mask_local_bandProj :
    (A.LA v).mask ((A.LA v).ge k) ≫ f.localMap v ≫ B.bandProj v k' l' =
    A.bandProj v k l ≫ (RCat.core T .L).map ((f.finiteMap v hv).app u w) :=
  byLiteral ((f.finiteMap v hv).laurent_proj (A.coords.band v) (B.coords.band v) u w)
    (by simp only [MatSystem.mat_comp]; rw [f.match_local v hv]; rfl)

@[reassoc] lemma local_app :
    A.bandIncl v k l ≫ f.localMap v ≫ B.bandProj v k' l' =
    (RCat.core T .L).map ((f.finiteMap v hv).app u w) :=
  byLiteral ((f.finiteMap v hv).laurent_app (A.coords.band v) (B.coords.band v) u w)
    (by simp only [MatSystem.mat_comp]; rw [f.match_local v hv]; rfl)

end

section
variable [T.AllObj] [T.AllMap]
    (ht : o ∈ t) (vs : v ∉ s) (vt : v ∉ t) (hv : v ≠ o)
    {d : A.Γ s a hs ⟶ B.Γ t b ht}
    (e : d ≫ B.exp t b ht v = A.exp s a hs v ≫ f.localMap v)
include e

lemma read_of_exp_int {k l k' l' : ℤ} (hk : (k:ℝ) ≤ -a v) (hk' : (k':ℝ) ≤ -b v)
    (u : (f.finiteMap v hv).Allows k k') (w : (f.finiteMap v hv).Allows l l') :
    d ≫ B.read t b ht vt l' hk' =
      A.read s a hs vs l hk ≫ (RCat.core T .L).map ((f.finiteMap v hv).app u w) := by
  rw [← B.exp_bandProj, ← A.exp_bandProj, ← Category.assoc, e, Category.assoc,Category.assoc,
    ← f.mask_local_bandProj hv u w, ← Category.assoc (A.exp ..) ((A.LA _).mask _)]
  have m : A.exp s a hs v ≫ (A.LA v).mask ((A.LA v).ge k) = _ :=
    (RCat.comp_mask_eq_self_iff ..).mpr fun _ x g =>
      A.exp_allows s a hs vs hk ((A.Γ s a hs).d x) g le_rfl
  rw [m]

lemma read_of_exp {k l k' l' : ℝ} (hk : k ≤ -a v) (hk' : k' ≤ -b v)
    (u : (f.finiteMap v hv).Allows k k') (w : (f.finiteMap v hv).Allows l l') :
    d ≫ B.read t b ht vt l' hk' =
      A.read s a hs vs l hk ≫ (RCat.core T .L).map ((f.finiteMap v hv).app u w) := by
  obtain ⟨K,r⟩ := exists_int_le k
  obtain ⟨L',z⟩ := exists_int_ge l'
  obtain ⟨x,p⟩ := (f.finiteMap v hv).low K
  obtain ⟨y,q⟩ := (f.finiteMap v hv).high L'
  obtain ⟨K',i⟩ := exists_int_le (min k' x)
  obtain ⟨L,j⟩ := exists_int_ge (max l y)
  obtain ⟨r',i⟩ := le_min_iff.mp i
  obtain ⟨z',j⟩ := max_le_iff.mp j
  have m := read_of_exp_int hs ht vs vt hv e (r.trans hk) (r'.trans hk')
    (p.mono le_rfl i) (q.mono j le_rfl)
  have m' := congrArg (· ≫ (RCat.core T .L).map ((B.band v).tr le_rfl z)) m
  rw [Category.assoc,B.read_tr,Category.assoc,← Functor.map_comp,Band.Hom.app_tr] at m'
  have : Mono ((RCat.core T .L).map ((B.band v).tr r' (le_refl l'))) :=
    (((B.frame.band v).suffix r' l').map _).mono
  rw [← cancel_mono ((RCat.core T .L).map ((B.band v).tr r' (le_refl l'))),Category.assoc,
    B.read_tr,m',Category.assoc,← Functor.map_comp,Band.Hom.app_tr,
    ← A.read_tr s a hs vs L hk r le_rfl, ← A.read_tr s a hs vs L hk le_rfl z']
  rw [Category.assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp,
    Band.Hom.tr_app,Band.Hom.tr_app]

end
end Hom
end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
