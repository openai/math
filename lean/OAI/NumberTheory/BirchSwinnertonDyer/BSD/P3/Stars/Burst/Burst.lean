module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AcyclicProof
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Awning


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

namespace Burst

variable {ℓ : ℝ}

omit [Group G] in
section

/-- A unit of length is ℓ/8; also used for taper width. -/
structure Shines (ℓ bw : ℝ) (a : Awning) : Prop where
  rim : a.rim = ℓ/8
  large : ℓ/8 ≤ a.hi - a.lo
  tall : bw < (ℓ/8) * a.height

lemma Shines.big {bw} {a} (h : Shines ℓ bw a) (s : a.hi - a.lo ≤ 5*(ℓ/8)) :
    BigWind ℓ bw (fun _ : G => a.window) := by
  have pos : 0 < ℓ/8 := h.rim ▸ a.rim_pos
  have span : a.span < ℓ := by
    rw [Awning.span,h.rim]
    linarith
  exact ⟨a.super G span
    (h.tall.trans_le (mul_le_mul_of_nonneg_right h.large a.pos.le)),fun _ _ => rfl⟩


open Real

lemma same_left (a b : Awning)
    (l : a.lo = b.lo) (r : a.rim = b.rim) (h : a.height = b.height)
    {t} (x : t ≤ a.hi) (y : t ≤ b.hi) : a.window t = b.window t := by
  rw [Awning.apply,Awning.apply,Window.plateau_apply a.rim_pos,
    Window.plateau_apply b.rim_pos,h,l,r]
  rw [smoothTransition.one_of_one_le
      (show 1 ≤ (a.hi+b.rim-t)/b.rim by rw [le_div_iff₀ b.rim_pos]; linarith),
    smoothTransition.one_of_one_le
      (show 1 ≤ (b.hi+b.rim-t)/b.rim by rw [le_div_iff₀ b.rim_pos]; linarith)]

lemma same_right (a b : Awning)
    (u : a.hi = b.hi) (r : a.rim = b.rim) (h : a.height = b.height)
    {t} (x : a.lo ≤ t) (y : b.lo ≤ t) : a.window t = b.window t := by
  rw [Awning.apply,Awning.apply,Window.plateau_apply a.rim_pos,
    Window.plateau_apply b.rim_pos,h,u,r]
  rw [smoothTransition.one_of_one_le
      (show 1 ≤ (t-(a.lo-b.rim))/b.rim by rw [le_div_iff₀ b.rim_pos]; linarith),
    smoothTransition.one_of_one_le
      (show 1 ≤ (t-(b.lo-b.rim))/b.rim by rw [le_div_iff₀ b.rim_pos]; linarith)]

lemma induction_one {bw} (pos : 0 < ℓ)
    (P : Awning → Prop)
    (short : ∀ a, BigWind ℓ bw (fun _ : G => a.window) → P a)
    (cut : ∀ a l r m : Awning, WindCut (fun _ : G => a.window)
      (fun _ => l.window) (fun _ => r.window) (fun _ => m.window) →
      P l → P r → P m → P a) :
    ∀ a, Shines ℓ bw a → P a := by
  have k : 0 < ℓ/8 := by positivity
  suffices ∀ n : ℕ, ∀ a, Shines ℓ bw a → a.hi - a.lo < n*(ℓ/8) → P a by
    intro a h
    obtain ⟨n,u⟩ := exists_nat_gt ((a.hi - a.lo)/(ℓ/8))
    exact this n a h ((div_lt_iff₀ k).mp u)
  intro n
  induction n with
  | zero =>
    intro a h s
    norm_num at s
    exact (a.lt.not_gt s).elim
  | succ n ih =>
    intro a h s
    rcases le_or_gt (a.hi-a.lo) (5*(ℓ/8)) with len|len
    · exact short a (h.big len)
    push_cast at s
    let x := (3*a.lo+2*a.hi)/5
    let y := (2*a.lo+3*a.hi)/5
    have ax : a.lo < x := by unfold x; linarith only [a.lt]
    have xy : x < y := by unfold x y; linarith only [a.lt]
    have ya : y < a.hi := by unfold y; linarith only [a.lt]
    let l : Awning := { a with hi := y, lt := ax.trans xy }
    let r : Awning := { a with lo := x, lt := xy.trans ya }
    let m : Awning := { a with lo := x, hi := y, lt := xy }

    have la := l.mono a rfl le_rfl le_rfl ya.le
    have ra := r.mono a rfl le_rfl ax.le le_rfl
    have L {t} (h : t ≤ y) := same_left l a rfl rfl rfl h (h.trans ya.le)
    have R {t} (h : x ≤ t) := same_right r a rfl rfl rfl h (ax.le.trans h)
    refine cut a l r m ⟨?_,?_,?_⟩
      (ih l ⟨h.rim,by dsimp [l,y]; linarith only [k,len],h.tall⟩ (by dsimp [l,y]; linarith only [len,s,k]))
      (ih r ⟨h.rim,by dsimp [r,x]; linarith only [k,len],h.tall⟩ (by dsimp [r,x]; linarith only [len,s,k]))
      (ih m ⟨h.rim,by dsimp [m,x,y]; linarith only [k,len],h.tall⟩ (by dsimp [m,x,y]; linarith only [len,s,k]))
    · intro _ t
      refine le_antisymm ?_ (max_le (la t) (ra t))
      obtain ht|ht := le_total t y
      · exact le_max_of_le_left (L ht).ge
      · exact le_max_of_le_right (R (xy.le.trans ht)).ge
    · intro _ t
      exact le_antisymm
        (le_min (m.mono l rfl le_rfl ax.le le_rfl t)
          (m.mono r rfl le_rfl le_rfl ya.le t))
        ((min_comm _ _).trans_le (m.min_le r l rfl rfl le_rfl le_rfl le_rfl le_rfl t))
    · refine ⟨y-x,sub_pos.mpr xy,fun _ t z lt gt => ?_⟩
      have p : y < t := lt_of_not_ge fun h => lt.not_ge ((ra t).trans (L h).ge)
      have q : z < x := lt_of_not_ge fun h => gt.not_ge ((la z).trans (R h).ge)
      linarith only [p,q,le_abs_self (t-z)]

end

variable [LinearOrder ι] {J D : Finset ι} {i : ι} {bw : ι → ℝ}

omit [Group G] in
section

def awnings (G : Type) (a : ι → Awning) (i : ι) := fun _ : G => (a i).window

lemma changed (A : Aster ι G) (a : ι → Awning) (i : ι) (x : Awning) (s : Finset ι) :
    A.put (awnings G (Function.update a i x)) s =
      if i ∈ s then (A.put (awnings G a) s).setWind i (fun _ => x.window)
      else A.put (awnings G a) s := by
  unfold awnings
  split <;> rename_i h <;> refine Aster.ext rfl rfl ?_ <;> funext j
  · obtain rfl|n := eq_or_ne j i
    · simp [Aster.put_wind,h]
    · rw [Aster.setWind_wind_of_ne _ n]
      simp [Aster.put_wind,n]
  · obtain rfl|n := eq_or_ne j i
    · simp [Aster.put_wind,h]
    · simp [Aster.put_wind,n]

structure Camp (b : Base ι G) (J : Finset ι) where
  base : Subtype b.Valid
  dj : Disjoint base.val.face J
  axes : (↑J : Set ι) ⊆ b.axes

def Camp.event (c : Camp b J) (a : ι → Awning) : Insertion b.Valid J where
  base := c.base.val
  w := awnings G a
  disjoint := c.dj
  good _ h := c.base.property.put (fun _ g => c.axes (h g))
    (fun _ _ => b.palette.const _)

end

namespace Camp

variable (c : Camp b J)

lemma cut (a : ι → Awning) (i : ι) (x l r m : Awning)
    (k : WindCut (fun _ : G => x.window) (fun _ => l.window)
      (fun _ => r.window) (fun _ => m.window)) (s) :
    let f := fun y => (c.event (Function.update a i y)).stars.obj s
    Mayer.Square (f x) (f l) (f r) (f m) := by
  intro f
  have e y : (f y).val = _ := changed c.base.val a i y s.val
  by_cases h : i ∈ s.val
  · simp only [h,_root_.ite_true] at e
    left
    rw [e,e,e,e]
    exact k.cutLike (Aster.leaf_put (c.dj.mono_right s.property) _ h)
  · simp only [h,_root_.ite_false] at e
    exact Or.inr ⟨Subtype.ext ((e x).trans (e l).symm),
      Subtype.ext ((e x).trans (e r).symm),Subtype.ext ((e x).trans (e m).symm)⟩

lemma passes [Abelian C] {X : Subtype b.Valid ⥤ C}
    (pos : 0 < ℓ) (hx : Tests13 X ℓ bw)
    (a : ι → Awning) (k : ∀ i ∈ J, Shines ℓ (bw i) (a i)) :
    Mayer.Pass X (c.event a) := by
  let Small i (v : Awning) := BigWind ℓ (bw i) (fun _ : G => v.window)
  suffices ∀ S : Finset ι, ∀ a, (∀ i ∈ S, Shines ℓ (bw i) (a i)) →
      (∀ i ∈ J, i ∉ S → Small i (a i)) → Mayer.Pass X (c.event a)
    from this J a k (fun _ h n => (n h).elim)
  intro S
  induction S using Finset.induction with
  | empty =>
    intro a _ small
    exact hx.insert _ (fun i hi => small i hi (Finset.notMem_empty _))
  | @insert i S n ih =>
    intro a big small
    have h := big i (Finset.mem_insert_self _ _)
    rw [← Function.update_eq_self i a]
    refine induction_one (G:=G) pos
      (fun x => Mayer.Pass X (c.event (Function.update a i x))) ?_ ?_ _ h
    · intro x sx
      apply ih
      · intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun e => n (e ▸ hj))]
        exact big j (Finset.mem_insert_of_mem hj)
      · intro j hj r
        obtain rfl|e := eq_or_ne j i
        · rw [Function.update_self]; exact sx
        · rw [Function.update_of_ne e]
          exact small j hj (by simp [e,r])
    · intro x l r m z
      exact Mayer.Pass.square hx.toSubdivision hx.epic (c.cut a i x l r m z)

end Camp

/-- Omission cube parameters. -/
structure Stage (b : Base ι G) (D J : Finset ι) (ℓ : ℝ) (bw : ι → ℝ) where
  root : ι
  mem : root ∈ D
  dj : Disjoint D J
  axesD : (↑D : Set ι) ⊆ b.axes
  axesJ : (↑J : Set ι) ⊆ b.axes
  pos : 0 < ℓ

namespace Stage

open Real

variable (p : Stage b D J ℓ bw)

omit [Group G] [LinearOrder ι] in
section

def tarp (n : ℕ) (i : ι) : Awning where
  lo := -(n+ℓ/8)
  hi := n+ℓ/8
  height := n + |bw i| / (ℓ/8) + 1
  lt := by have := p.pos; linarith
  pos := by have := p.pos; positivity
  rim := ℓ/8
  rim_pos := by have := p.pos; positivity

lemma shines (n i) : Shines ℓ (bw i) (p.tarp n i) := by
  have := p.pos
  refine ⟨rfl,by dsimp [tarp]; linarith,?_⟩
  have k : |bw i| < (p.tarp n i).height * (ℓ/8) := by
    rw [← div_lt_iff₀ (by positivity)]
    dsimp [tarp]; linarith
  rw [mul_comm]
  exact (le_abs_self _).trans_lt k

lemma larger {m n} (h : m ≤ n) (i) : (p.tarp m i).window ≤ (p.tarp n i).window := by
  refine Awning.mono _ _ rfl ?_ ?_ ?_ <;> dsimp [tarp] <;> gcongr

lemma high (n : ℕ) (i) {x : ℝ} (h : |x| ≤ n) : (n:ℝ) ≤ (p.tarp n i).window x := by
  have := p.pos
  obtain ⟨l,r⟩ := abs_le.mp h
  rw [(p.tarp n i).core (by constructor <;> dsimp [tarp] <;> linarith)]
  dsimp [tarp]
  have : 0 ≤ |bw i|/(ℓ/8) := by positivity
  linarith

def camp (n : ℕ) : Camp b J where
  base := ⟨⟨D,p.root,p.mem,awnings G (p.tarp n)⟩,p.axesD,fun _ => b.palette.const _⟩
  dj := p.dj
  axes := p.axesJ

def atNat (n : ℕ) : Insertion b.Valid J :=
  (p.camp n).event (p.tarp n)

end

lemma passes [Abelian C] {X : Subtype b.Valid ⥤ C} (hx : Tests13 X ℓ bw) (n) :
    Mayer.Pass X (p.atNat n) :=
  (p.camp n).passes p.pos hx _ (fun i _ => p.shines n i)

def maskStar (n) (s) := ((p.atNat n).stars.obj s).val

lemma face (n s) : (p.maskStar n s).face = D ∪ s.val :=
  Aster.put_face _ _ _

lemma wind (n s) (i g) : (p.maskStar n s).wind i g = (p.tarp n i).window := by
  change ((p.camp n).base.val.put (awnings G (p.tarp n)) s.val).wind _ _ = _
  rw [Aster.put_wind]
  split <;> rfl

omit [LinearOrder ι] in
lemma root_eq (n s) : (p.maskStar n s).root = p.root := rfl

lemma anti {m n} (h : m ≤ n) (s) : p.maskStar n s ≤ p.maskStar m s := by
  refine Aster.le_root (by rw [p.face,p.face]) (by rw [p.root_eq,p.root_eq]) ?_
  intro i _ g
  rw [p.wind,p.wind]
  exact p.larger h _

lemma cofinal (s) (A : Subtype b.Valid) (a : A.val.face = D ∪ s.val) :
    ∃ n, p.maskStar n s ≤ A.val := by
  obtain ⟨R,hr,h⟩ := ((Filter.eventually_ge_atTop 0).and A.property.eventually_bounded).exists
  obtain ⟨n,k⟩ := exists_nat_gt (R + exp R * R)
  have r : R ≤ n := (le_add_of_nonneg_right (by positivity : 0 ≤ exp R * R)).trans k.le
  have e : (p.maskStar n s).face ⊆ A.val.face := by rw [p.face,a]
  refine ⟨n,e,?_⟩
  intro x hx
  obtain ⟨t,d⟩ := h x hx
  refine ⟨fun i hi => hx.1 i (e hi),?_⟩
  intro i hi
  have i' := e hi.1
  have j := e (p.maskStar n s).root_mem
  rw [p.wind]
  exact lt_of_le_of_lt
    (add_le_add (d _ i' _ j hi.2)
      (mul_le_mul (exp_le_exp.mpr (abs_le.mp (t _ j _ i')).2)
        (d _ j _ i' hi.2.symm) (hx.1 _ j).le (exp_pos _).le))
    (k.trans_le (p.high n i ((t _ i' _ j).trans r)))

/-- Inverse tower of stars. -/
def tower : ℕᵒᵖ ⥤ Subsets J ⥤ Subtype b.Valid where
  obj n := (p.atNat n.unop).stars
  map f := { app s := homOfLE (p.anti f.unop.le s) }

end Stage
end Burst

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
