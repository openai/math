module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Relocate

/-!
# Maps between scopes

A chamber gives a `PCat` setting on each scope. We can extend to
larger scopes by multiplying matrices with dormant static projectors.

* `D.base s`, `D.extend h`, `D.C s` (complexes), `D.send h`.
* `D.Morl` partial map between objects sent into a common scope;
  `D.lend` to larger scope; `D.appear` in same native scope.
* `D.atZone i X`: X at index i. Commutes definitionally with
  sending to larger scope.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol BSD.SharedCat

namespace BSD.P6.Route.Chamber

variable {A : Type*} [Category A] [Preadditive A] [Linear ℝ A] [CostCat A]
  {W : A} {I : Type*} {u : I → ℝ}
  (D : Chamber W u) {s t q a b c : Scope}

abbrev base (s : Scope) : PBase W I :=
  PBase.basic W u (fun _ => D.S s) (fun _ => D.closed s)

lemma canExtend (h : s ⊆ t) :
    (D.base s).CanExtend (D.base t) (D.p (t \ s)) where
  can := { (D.base s).can_id with supp := fun _ => D.mono h }
  comm i _ hx := D.comm disjoint_sdiff_self_right hx (D.mem _ i)
  supp i := D.mono (Finset.sdiff_subset) (D.mem _ i)
  weight := D.weight _
  idem := D.idem _


variable [CostLinear ℝ A]

abbrev extend (h : s ⊆ t) : PCat (D.base s) ⥤ PCat (D.base t) :=
  PCat.extend (D.canExtend h)

lemma extend_rfl (s : Scope) :
    D.extend (s:=s) Finset.Subset.rfl = 𝟭 _ := by
  refine Eq.trans ?_ (Eq.trans (PCat.extend_one (D.base s).can_id) (PCat.reindex_id _))
  refine PCat.extend_congr _ _ (fun i => ?_)
  simp [D.empty]

lemma extend_trans (h : s ⊆ t) (g : t ⊆ a) :
    D.extend h ⋙ D.extend g = D.extend (h.trans g) := by
  refine (PCat.extend_comp _ _).trans (PCat.extend_congr _ _ fun i => ?_)
  rw [← D.union]
  have e : (t \ s) ∪ (a \ t) = a \ s := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    specialize @h i
    specialize @g i
    tauto
  rw [e]

abbrev C (s : Scope) := CochainComplex (PCat (D.base s)) ℤ

abbrev send (h : s ⊆ t) (X : D.C s) : D.C t :=
  CImage (D.extend h) X

lemma send_rfl (X : D.C s) : D.send Finset.Subset.rfl X = X :=
  CImage_congr (D.extend_rfl _) rfl

lemma send_trans (h : s ⊆ t) (g : t ⊆ a) (X : D.C s) :
    D.send g (D.send h X) = D.send (h.trans g) X :=
  CImage_congr (D.extend_trans h g) rfl


abbrev Morl (k : ℤ) (hs : s ⊆ a) (ht : t ⊆ a) (X : D.C s) (Y : D.C t) :=
  PMor k (D.send hs X) (D.send ht Y)

variable {k : ℤ}

def appear (hs : s ⊆ a) {X Y : D.C s} (f : PMor k X Y) : D.Morl k hs hs X Y :=
  f.map (D.extend hs)

lemma appear_mat (hs : s ⊆ a) {X Y : D.C s} (f : PMor k X Y) (n) :
    ((D.appear hs f).f n).mat = (f.f n).mat.rightConst (D.p (a \ s)) := rfl

variable {hs : s ⊆ a} {ht : t ⊆ a} {hq : q ⊆ a}
  {X : D.C s} {Y : D.C t} {Z : D.C q}

def lend (h : a ⊆ b) (f : D.Morl k hs ht X Y) :
    D.Morl k (hs.trans h) (ht.trans h) X Y :=
  f.carry (D.extend h) (D.send_trans hs h X) (D.send_trans ht h Y)


lemma cast_mat {S S' T T' : D.C a} (h : S = S') (j : T = T')
    (f : PMor k S T) (n) :
    HEq (((f.cast h j).f n).mat) ((f.f n).mat) := by subst_vars; rfl

lemma lend_mat (h : a ⊆ b) (f : D.Morl k hs ht X Y) (n) :
    ((D.lend h f).f n).mat = (f.f n).mat.rightConst (D.p (b \ a)) :=
  eq_of_heq (D.cast_mat (D.send_trans ..) (D.send_trans ..) (f.map (D.extend h)) n)

lemma lend_rfl (f : D.Morl k hs ht X Y) :
    D.lend Finset.Subset.rfl f = f :=
  PMor.carry_id _ (D.extend_rfl _) _ _ _

lemma lend_trans (h : a ⊆ b) (j : b ⊆ c) (f : D.Morl k hs ht X Y) :
    D.lend j (D.lend h f) = D.lend (h.trans j) f :=
  PMor.carry_trans _ _ _ _ _ _ _ (D.extend_trans h j) _ _ _

lemma lend_appear (hs : s ⊆ a) (h : a ⊆ b) {Y : D.C s} (f : PMor k X Y) :
    D.lend h (D.appear hs f) = D.appear (hs.trans h) f :=
  PMor.carry_trans _ rfl rfl _ _ _ _ (D.extend_trans hs h) rfl rfl f

lemma lend_comp (h : a ⊆ b) (f : D.Morl k hs ht X Y) (g : D.Morl k ht hq Y Z) :
    D.lend h (f.comp g) = (D.lend h f).comp (D.lend h g) :=
  PMor.carry_comp _ _ _ _ _ _


lemma delayed_appear (hs : s ⊆ a) {Y : D.C s} {f : PMor k X Y}
    {r} (hf : f.Delayed r) : (D.appear hs f).Delayed r :=
  hf.map _

lemma delayed_lend (h : a ⊆ b) {f : D.Morl k hs ht X Y}
    {r} (hf : f.Delayed r) : (D.lend h f).Delayed r :=
  hf.carry _ _ _

lemma delEq_lend (h : a ⊆ b) {f g : D.Morl k hs ht X Y}
    {r} (e : PMor.DelEq r f g) : PMor.DelEq r (D.lend h f) (D.lend h g) :=
  e.carry _ _ _

variable (i : I)

abbrev point (s : Scope) : PCat (D.base s) ⥤ PCat ((D.atIndex i).base s) :=
  PCat.point (D.base s) i

lemma point_extend (h : s ⊆ t) :
    D.extend h ⋙ D.point i t = D.point i s ⋙ (D.atIndex i).extend h := rfl

abbrev atZone (X : D.C s) : (D.atIndex i).C s :=
  CImage (D.point i s) X

lemma atZone_send (h : s ⊆ t) (X : D.C s) :
    D.atZone i (D.send h X) = (D.atIndex i).send h (D.atZone i X) := rfl

def atMorl (f : D.Morl k hs ht X Y) :
    (D.atIndex i).Morl k hs ht (D.atZone i X) (D.atZone i Y) :=
  f.map (D.point i a)


lemma atMorl_mat (f : D.Morl k hs ht X Y) (n) (u : Unit) :
    ((D.atMorl i f).f n).mat u = (f.f n).mat i := rfl

lemma atMorl_comp (f : D.Morl k hs ht X Y) (g : D.Morl k ht hq Y Z) :
    D.atMorl i (f.comp g) = (D.atMorl i f).comp (D.atMorl i g) :=
  PMor.map_comp (D.point i a) f g

lemma atMorl_appear (hs : s ⊆ a) {Y : D.C s} (f : PMor k X Y) :
    D.atMorl i (D.appear hs f) =
      (D.atIndex i).appear hs (f.map (D.point i s)) := rfl

lemma atMorl_lend (h : a ⊆ b) (f : D.Morl k hs ht X Y) :
    D.atMorl i (D.lend h f) =
      (D.atIndex i).lend h (D.atMorl i f) :=
  f.carry_square _ (D.send_trans ..) (D.send_trans ..) _ rfl rfl
    _ _ (D.point_extend i h)
    (D.atZone_send i hs X) (D.atZone_send i ht Y)
    ((D.atIndex i).send_trans ..) ((D.atIndex i).send_trans ..)

lemma delayed_atMorl {f : D.Morl k hs ht X Y}
    {r} (hf : f.Delayed r) : (D.atMorl i f).Delayed r :=
  hf.map (D.point i a)

lemma delEq_atMorl {f g : D.Morl k hs ht X Y}
    {r} (e : PMor.DelEq r f g) : PMor.DelEq r (D.atMorl i f) (D.atMorl i g) :=
  e.map (D.point i a)

end BSD.P6.Route.Chamber

end OAI.NumberTheory.BirchSwinnertonDyer
