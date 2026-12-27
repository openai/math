module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Carol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived

/-!
# Band calculations via a local page

* A page = single root pin quotient. Given a natural transformation
  on pages, descend to marked spokes and read at any index. This
  respects composition/addition and takes unary matrices to
  bracketed formulas.
* The slot inverses of Carol therefore give actual inverses (up to
  the integer scalar) on each band interval, with support via
  the reading window. Likewise for archimedean block decompositions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory SharedCat QSlot P2

namespace SharedCat.QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Preadditive C] [Limits.HasCokernels C]
variable {F G H : T ⥤ C} {ps qs : List (Cut T)}
variable (x : Restr F ps qs) (y : Restr G ps qs) (z : Restr H ps qs)

def side (f : QSlot F ps ⟶ QSlot G ps) :=
  ((Sat.ofNat f).descend x y).nat

lemma side_comm (f) : res _ _ _ x ≫ side x y f = f ≫ res _ _ _ y := by
  rw [side,Sat.res_descend_nat, Sat.nat_ofNat]

lemma side_add (f g) : side x y (f+g) = side x y f + side x y g := by
  rw [← cancel_epi (res _ _ _ x),Preadditive.comp_add, side_comm,side_comm,side_comm,Preadditive.add_comp]

lemma side_id : side x x (𝟙 _) = 𝟙 _ := by
  rw [← cancel_epi (res _ _ _ x),side_comm]; simp

lemma side_comp (f g) : side x z (f ≫ g) = side x y f ≫ side y z g := by
  rw [← cancel_epi (res _ _ _ x),side_comm,← Category.assoc (res ..),side_comm]
  rw [Category.assoc,Category.assoc,side_comm]

lemma side_map (f : F ⟶ G) : side x y (map ps f) = map qs f := by
  rw [side, ← Sat.ofNat_qslot,Sat.descend_qslot,Sat.nat_qslot,Sat.nat_ofNat]

end SharedCat.QSlot

private lemma airBasic {I T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Finite I] [Category* D] [Abelian D] {X Y : Sh I T D}
    (f : Sat X Y 0) (a : T) :
    (Γmap f.nat).app a = f.Γ.app a a (add_zero _).le := by rfl

namespace P4
namespace WX

variable {C : Context} {W : WX C}

-- Also in [GrayTint](P4/GrayTint.lean) (other direction of dependencies).
private lemma Box.SeesG.send_addRefrain {x y : W.Box} {X Y : Dress C} {i}
    (hx : x.Sees i X) (hy : y.Sees i Y) (f g) :
    hx.send hy (f+g) = hx.send hy f + hx.send hy g := by
  simp [Box.SeesG.send]

namespace Pose.Lays

variable {p : W.Pose} {X : W.α → Ribbon}
variable (h : p.Lays X) (v : W.Plc) (k l : W.Depth) (i : W.α)
variable {x y z : Wrd Unit}

attribute [local irreducible] Γ Γmap

lemma step_frost (x) :
    Restr (W.station.X (p.beam x)) [W.pin p.root v (l-k)] (h.frost v (l-k)) :=
  killed_of_subset _ (h.pin_sub_frost ..)

abbrev staves (x) :=
  QSlot (W.station.X (p.beam x)) (h.frost v (l-k))

abbrev staff (x) := (Γ (h.staves v k l x)).obj (h.top (v.single (-k)))

def refrainSlot (f : p.page v (l-k) x ⟶ p.page v (l-k) y) :
    h.staves v k l x ⟶ h.staves v k l y :=
  side (h.step_frost v k l x) (h.step_frost v k l y) f

def refrainB (f : p.page v (l-k) x ⟶ p.page v (l-k) y) :
    h.staff v k l x ⟶ h.staff v k l y :=
  (Γmap (h.refrainSlot v k l f)).app _

attribute [local instance_reducible] QSlot

lemma refrainB_add (f g : p.page v (l-k) x ⟶ p.page v (l-k) y) :
    h.refrainB v k l (f+g) = h.refrainB v k l f + h.refrainB v k l g := by
  unfold refrainB refrainSlot; rw [side_add,Γmap_add]; rfl

lemma refrainB_comp
    (f : p.page v (l-k) x ⟶ p.page v (l-k) y) (g : p.page v (l-k) y ⟶ p.page v (l-k) z) :
    h.refrainB v k l (f ≫ g) = h.refrainB v k l f ≫ h.refrainB v k l g := by
  unfold refrainB refrainSlot; rw [side_comp _ (h.step_frost v k l y),Γmap_comp]; rfl

lemma refrainB_id (x) : h.refrainB v k l (𝟙 (p.page v (l-k) x)) = 𝟙 _ := by
  unfold refrainB refrainSlot; rw [side_id,Γmap_id]; rfl

variable [Subsingleton W.α]

include h in
lemma stanza (x) : p.Lays (fun i => (X i).tag x) :=
  h.tag (.const ..) (.inl (Log.Budget.light_finite _))

lemma refrainSlot_pageMap {f} (hf : Wrd.Unary x y f) :
    h.refrainSlot v k l (p.pageMap v (l-k) x y f) =
      W.station.eval0 (h.frost v (l-k))
        (p.unary (x:=fun _ => x) (y:=fun _ => y) (fun _ => f)) := by
  rw [refrainSlot,pageMap,side_map]
  exact (p.beam_works hf).has.evalX0_qslot ((h.stanza x).frost_face ..)
    ((h.stanza y).frost_face ..)

lemma refrainB_pageMap {f} (hf : Wrd.Unary x y f) :
    h.refrainB v k l (p.pageMap v (l-k) x y f) =
      (h.stanza x).frostB (h.stanza y) v k l (p.unary (fun _ => f)) := by
  rw [refrainB,h.refrainSlot_pageMap _ _ _ hf]
  exact airBasic (W.station.eval _ _ _) _

abbrev stave (X : W.α → Ribbon) (v : W.Plc) (k l : W.Depth) (i) (x) :=
  ((((X i).tag x).wide C).band (v i)).B (k i) (l i)

abbrev glimpse (x) :=
  ((h.stanza x).records.capturesB v k l).sees i

def refrain (f : p.page v (l-k) x ⟶ p.page v (l-k) y) :
    stave X v k l i x ⟶ stave X v k l i y :=
  (h.glimpse v k l i x).send (h.glimpse v k l i y) (h.refrainB v k l f)

lemma refrain_id (x) : h.refrain v k l i (𝟙 (p.page v (l-k) x)) = 𝟙 _ := by
  rw [refrain,refrainB_id]
  exact Box.SeesG.send_id _

lemma refrain_comp
    (f : p.page v (l-k) x ⟶ p.page v (l-k) y) (g : p.page v (l-k) y ⟶ p.page v (l-k) z) :
    h.refrain v k l i (f ≫ g) = h.refrain v k l i f ≫ h.refrain v k l i g := by
  rw [refrain,refrainB_comp]
  exact Box.SeesG.send_comp _ (h.glimpse v k l i y) _ _ _

lemma refrain_add (f g : p.page v (l-k) x ⟶ p.page v (l-k) y) :
    h.refrain v k l i (f+g) = h.refrain v k l i f + h.refrain v k l i g := by
  rw [refrain,refrainB_add]
  exact Box.SeesG.send_addRefrain _ _ _ _

def refrainHom (x y) :
    (p.page v (l-k) x ⟶ p.page v (l-k) y) →+ (stave X v k l i x ⟶ stave X v k l i y) :=
  AddMonoidHom.mk' _ (h.refrain_add v k l i)

lemma refrain_over (f : p.page v (l-k) x ⟶ p.page v (l-k) y) :
    (h.refrain v k l i f).over (C.R.palette.live (W.support i)) :=
  Box.SeesG.send_over _ _ _

lemma refrain_arrow {f} (hf : Wrd.Unary x y f) (e : x.coeff.IsEquivariant y.coeff f)
    {hk hl} :
    h.refrain v k l i (p.pageMap v (l-k) x y f) =
      ((Ribbon.arrow C ((X i).tag x) ((X i).tag y) f).localMap (v i)).app
        (k:=k i) (l:=l i) (k':=k i) (l':=l i) hk hl := by
  have : Nonempty W.α := ⟨i⟩
  rw [refrain,h.refrainB_pageMap _ _ _ hf]
  exact ((h.stanza x).onB_arrow (h.stanza y) (Log.Budget.light_finite _)
    (hf.ctrl _) v (fun _ => e) k l).lifts i

lemma refrain_cast (x) (n : ℕ) :
    h.refrain v k l i (CatCenter.app n (p.page v (l-k) x)) = n • 𝟙 _ := by
  rw [CatCenter.app_natCast,← h.refrain_id v k l i]
  exact map_nsmul (h.refrainHom v k l i x x) n _

lemma refrain_invertible {n : ℕ} {f : p.page v (l-k) x ⟶ p.page v (l-k) y}
    (hf : CatCenter.Invertible n f) :
    ∃ g, h.refrain v k l i f ≫ g = n • 𝟙 _ ∧ g ≫ h.refrain v k l i f = n • 𝟙 _ ∧
      g.over (C.R.palette.live (W.support i)) := by
  obtain ⟨g,a,b⟩ := hf
  exact ⟨_,by rw [← refrain_comp,a,refrain_cast],by rw [← refrain_comp,b,refrain_cast],
    h.refrain_over _ _ _ _ g⟩

lemma refrain_sum {J : Type*} (s : Finset J) (f : J → (p.page v (l-k) x ⟶ p.page v (l-k) y)) :
    h.refrain v k l i (∑ j ∈ s, f j) = ∑ j ∈ s, h.refrain v k l i (f j) :=
  map_sum (h.refrainHom v k l i x y) ..

include h in
lemma refrain_arch (x : Wrd Unit) :
    ∃ (row : x.ι → (stave X W.north k l i x ⟶ stave X W.north k l i 1))
      (col : x.ι → (stave X W.north k l i 1 ⟶ stave X W.north k l i x)),
      (∑ j, row j ≫ col j) = 𝟙 _ ∧ ∀ j a, col j ≫ row a = if j = a then 𝟙 _ else 0 := by
  have : Nonempty W.α := ⟨i⟩
  obtain ⟨r,c,s,d⟩ := p.page_arch_rows (l-k) x
  refine ⟨fun j => h.refrain W.north k l i (r j),fun j => h.refrain W.north k l i (c j),?_,?_⟩
  · simp only [← refrain_comp, ← refrain_sum,s,refrain_id]
  · intro j a
    rw [← refrain_comp,d]
    split
    · exact refrain_id ..
    · exact map_zero (h.refrainHom _ _ _ _ _ _)

end Pose.Lays
end WX

namespace Ribbon

open WX Pose

variable {C : Context} {X : Ribbon} {a b : ℝ}

lemma Valid.arch_decomp_refrain {X : Ribbon} {C : Context}
    (hx : X.Valid C) (k l : ℝ) :
    let v : Place ℚ := .infinite ratInf
    let E := ((X.wide C).band v).B k l
    let S := (((X.tag 1).wide C).band v).B k l
    ∃ (row : X.coeff.ι → (E ⟶ S)) (col : X.coeff.ι → (S ⟶ E)),
      (∑ i, row i ≫ col i) = 𝟙 E ∧ ∀ i j, col i ≫ row j = if i = j then 𝟙 S else 0 := by
  apply hx.basecamp
  intro W _ _ i p _ _ h
  exact h.refrain_arch (.const _ k) (.const _ l) i X.coeff


/-- On the finite bands, words differing only by cutoff parameters
yield isomorphic objects after inverting p. -/
lemma Valid.bare_eq_finite_refrain {X : Ribbon} {C : Context}
    (hx : X.Valid C) {x y : Wrd Unit} (h : x.bare = y.bare)
    (p : Nat.Primes) (k l : ℝ) :
    let v : Place ℚ := .finite (ratPlace p)
    let E := (((X.tag x).wide C).band v).B k l
    let F := (((X.tag y).wide C).band v).B k l
    ∃ (n : ℕ) (f : E ⟶ F) (g : F ⟶ E),
      f ≫ g = (p : ℕ)^n • 𝟙 _ ∧ g ≫ f = (p : ℕ)^n • 𝟙 _ := by
  apply hx.basecamp
  intro W _ _ i u _ _ g
  let k' : W.Depth := .const _ k
  let l' : W.Depth := .const _ l
  obtain ⟨n,_,f⟩ := u.page_finite (l'-k') p h
  obtain ⟨_,a,b,_⟩ := g.refrain_invertible (south W p) k' l' i f
  exact ⟨n,_,_,a,b⟩


lemma primary_le_finite_refrain (hx : X.Valid C) (le : a ≤ b) (A : Primary)
    (p : Nat.Primes) (k l : ℝ) :
    let v : Place ℚ := .finite (ratPlace p)
    let h := primary_le_fits hx le A v
    let f := ((res C (X.prim A a) (X.prim A b)).localMap v).app (h.refl k) (h.refl l)
    let n := (p : ℕ)^(repay p a b (max (l-k) 0) * A.height)
    ∃ g, f ≫ g = n • 𝟙 _ ∧ g ≫ f = n • 𝟙 _ ∧ g.over (C.inBlock (X.axes C)) := by
  apply hx.basecamp
  intro W _ _ i u e _ g v h
  let k' : W.Depth := .const _ k
  let l' : W.Depth := .const _ l
  let x := Wrd.ins (.plus A) () a
  let y := Wrd.ins (.plus A) () b
  let j := south W p
  have I := u.page_cut (l'-k') p (a:=.plus A) le i
  have R := g.refrain_invertible j k' l' i I
  let m := (X.prim A a).identity (X.prim A b)
  have em : m = 1 := align_self _
  have mu : Wrd.Unary x y m := em.symm ▸ Wrd.Unary.cutoff le
  have me : x.coeff.IsEquivariant y.coeff m := by
    rw [em]
    exact Coeff.Hom.isEquivariant (𝟙 A.obj)
  rw [← em,g.refrain_arrow j k' l' i mu me (hk:=h.refl k) (hl:=h.refl l)] at R
  rw [e]
  exact R

end Ribbon
end P4
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
