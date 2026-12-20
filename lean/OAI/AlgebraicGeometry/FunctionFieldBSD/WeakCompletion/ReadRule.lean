module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.CechLow
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.ChartGAGA

/-!
# Čech coordinates as rules on points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {T S : Type} [CommRing T] [CommRing S]
    {X Y : Scheme.{0}} {ι : Type}

abbrev On (g : X ⟶ PSpace ι) (x : Sp T ⟶ X) (s : Finset ι) := ∀ i ∈ s, In g x i

structure Rule (g : X ⟶ PSpace ι) (test : Tests) (s : Finset ι) where
  val {T : Type} [CommRing T] (t : test T) (x : Sp T ⟶ X) (h : On g x s) : T
  nat {T S : Type} [CommRing T] [CommRing S] {t : test T} {d : test S}
    {x : Sp T ⟶ X} {y : Sp S ⟶ X} {h k}
    (φ : T →+* S) : Sp.map φ ≫ x = y → φ (val t x h) = val d y k

structure ReadRule (g : X ⟶ PSpace ι) (test : Tests) (A : AddCube ι) where
  eval {T : Type} [CommRing T] (t : test T) (x : Sp T ⟶ X)
    (s : Finset ι) (h : On g x s) : A.M s →+ T
  nat {T S : Type} [CommRing T] [CommRing S] {t : test T} {d : test S}
    {x : Sp T ⟶ X} {y : Sp S ⟶ X} {s h k}
    (φ : T →+* S) : Sp.map φ ≫ x = y →
    ∀ z, φ (eval t x s h z) = eval d y s k z
  res {T : Type} [CommRing T] {t : test T} {x : Sp T ⟶ X}
    {s u : Finset ι} (e : s ⊆ u) (h : On g x u) (z) :
    eval t x u h (A.res e z) = eval t x s (fun i a => h i (e a)) z
  realize {s : Finset ι} (hs : s.Nonempty) (r : Rule g test s) :
    ∃ z : A.M s, ∀ {T : Type} [CommRing T] t (x : Sp T ⟶ X) h,
      eval t x s h z = r.val t x h
  detect {s : Finset ι} (hs : s.Nonempty) {z w : A.M s} :
    (∀ {T : Type} [CommRing T] t (x : Sp T ⟶ X) h,
      eval t x s h z = eval t x s h w) → z = w

namespace ReadRule

variable {g : X ⟶ PSpace ι} {test : Tests} {A B : AddCube ι} (r : ReadRule g test A)
  [LinearOrder ι] [Fintype ι]

def node (z : A.cx.E 0) : Local g test where
  val t x i hi := r.eval t x {i} (by simpa [On]) (A.coord _ z)
  nat φ h := r.nat φ h _

lemma exists_node (b : Local g test) :
    ∃ z, ∀ {T : Type} [CommRing T] t (x : Sp T ⟶ X) i hi,
      (r.node z).val t x i hi = b.val t x i hi := by
  let q (i : ι) : Rule g test {i} :=
    ⟨fun t x h => b.val t x i (h _ (by simp)), fun φ => b.nat φ⟩
  choose f a using fun i => r.realize (by simp) (q i)
  obtain ⟨z,e⟩ := A.exists_zero f
  refine ⟨z, fun t x i hi => ?_⟩
  change r.eval t x _ _ (A.coord {i} z) = _
  rw [e]
  exact a ..

lemma cycle_zero (z : A.cx.E 0) : A.cx.Cycle z ↔ (r.node z).Compatible := by
  rw [A.cycle_zero]
  constructor
  · intro e T _ t x
    have same {i j} (h : i < j) (hi hj) :
        (r.node z).val t x i hi = (r.node z).val t x j hj := by
      have h' := congrArg (r.eval t x {i,j} (by simp [On,hi,hj])) (e i j h)
      rw [r.res,r.res] at h'
      exact h'
    intro i j hi hj
    rcases lt_trichotomy i j with h|rfl|h
    · exact same h hi hj
    · rfl
    · exact (same h hj hi).symm
  · intro h i j _
    refine r.detect (by simp) (fun t x a => ?_)
    rw [r.res,r.res]
    exact h t x i j (a _ (by simp)) (a _ (by simp))

section

variable (t : test T) (x : Sp T ⟶ X)

def edge (i j : ι) (hi : In g x i) (hj : In g x j) : A.cx.E 1 →+ T :=
  if i < j then (r.eval t x {i,j} (by simp [On,hi,hj])).comp (A.coord _)
  else if j < i then -(r.eval t x {j,i} (by simp [On,hi,hj])).comp (A.coord _)
  else 0

lemma edge_self (i : ι) (hi) (z) : r.edge t x i i hi hi z = 0 := by simp [edge]

lemma edge_swap (i j : ι) (hi hj) (z) :
    r.edge t x i j hi hj z = -r.edge t x j i hj hi z := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [edge,h,h.not_gt]
  · simp [edge]
  · simp [edge,h,h.not_gt]

lemma edge_lt {i j : ι} (h : i < j) (hi hj) (z) :
    r.edge t x i j hi hj z =
      r.eval t x {i,j} (by simp [On,hi,hj]) (A.coord _ z) := by
  rw [edge,ite_eq_left h]; rfl

lemma edge_d (i j : ι) (hi hj) (z : A.cx.E 0) :
    r.edge t x i j hi hj (A.cx.d (show (0:ℤ)+1 = 1 from rfl) z) =
      (r.node z).val t x i hi - (r.node z).val t x j hj := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [edge_lt _ _ _ h,A.boundary z h,map_sub,r.res,r.res]; rfl
  · rw [edge_self,sub_self]
  · rw [edge_swap,edge_lt _ _ _ h,A.boundary z h,map_sub,r.res,r.res,neg_sub]; rfl

end

private lemma triangle {J : Type} [LinearOrder J] [Finite J]
    {V : Type} [AddCommGroup V] (e : J → J → V)
    (self : ∀ i, e i i = 0) (swap : ∀ i j, e i j = -e j i)
    (ord : ∀ i j k, i < j → j < k → e i k = e i j + e j k)
    (i j k : J) : e i k = e i j + e j k := by
  have : Nonempty J := ⟨i⟩
  obtain ⟨a,m⟩ := Finite.exists_min (fun i : J => i)
  have lt {x y : J} (h : x < y) : e x y = e a y - e a x := by
    rcases (m x).eq_or_lt with he|g
    · subst x; rw [self,sub_zero]
    · rw [ord _ _ _ g h]; abel
  have any (x y : J) : e x y = e a y - e a x := by
    rcases lt_trichotomy x y with h|rfl|h
    · exact lt h
    · rw [self,sub_self]
    · rw [swap,lt h,neg_sub]
  rw [any i k,any i j,any j k]
  abel

lemma cycle_one (z : A.cx.E 1) : A.cx.Cycle z ↔
    ∀ {T : Type} [CommRing T] t (x : Sp T ⟶ X) i j k hi hj hk,
      r.edge t x i k hi hk z = r.edge t x i j hi hj z + r.edge t x j k hj hk z := by
  rw [A.cycle_one]
  constructor
  · intro e T _ t x i j k hi hj hk
    refine triangle (fun a b : {a // In g x a} => r.edge t x a b a.prop b.prop z)
      (fun _ => r.edge_self ..) (fun _ _ => r.edge_swap ..) ?_ ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
    rintro ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ h g
    dsimp only
    change i < j at h
    change j < k at g
    have he := congrArg (r.eval t x {i,j,k} (by simp [On,hi,hj,hk])) (e i j k h g)
    rw [map_add,r.res,r.res,r.res] at he
    rw [r.edge_lt t x h,r.edge_lt t x g,r.edge_lt t x (h.trans g)]
    exact he
  · intro e i j k h g
    refine r.detect (by simp) (fun t x a => ?_)
    have he := e t x i j k (a _ (by simp)) (a _ (by simp)) (a _ (by simp))
    rw [r.edge_lt t x h,r.edge_lt t x g,r.edge_lt t x (h.trans g)] at he
    rw [map_add,r.res,r.res,r.res]
    exact he

def cycle (z : A.cx.E 1) (hz : A.cx.Cycle z) : Cocycle g test where
  val t x i j hi hj := r.edge t x i j hi hj z
  trans := (r.cycle_one z).mp hz
  nat φ e := by
    unfold edge
    split
    · exact r.nat φ e _
    split
    · simp only [AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,map_neg]
      exact congrArg Neg.neg (r.nat φ e _)
    · exact map_zero _

lemma exists_edge (c : Cocycle g test) :
    ∃ z, A.cx.Cycle z ∧ ∀ {T : Type} [CommRing T] t (x : Sp T ⟶ X) i j hi hj,
      c.val t x i j hi hj = r.edge t x i j hi hj z := by
  let q (i j : ι) : Rule g test {i,j} :=
    ⟨fun t x h => c.val t x i j (h _ (by simp)) (h _ (by simp)), fun φ => c.nat φ⟩
  choose f a using fun i j => r.realize (by simp) (q i j)
  obtain ⟨z,e⟩ := A.exists_one (fun i j _ => f i j)
  have eq {T : Type} [CommRing T] (t : test T) (x : Sp T ⟶ X) (i j : ι) (hi hj) :
      c.val t x i j hi hj = r.edge t x i j hi hj z := by
    have self : c.val t x i i hi hi = 0 := by
      simpa using (c.trans t x i i i hi hi hi).symm
    rcases lt_trichotomy i j with h|rfl|h
    · rw [r.edge_lt _ _ h,e _ _ h]
      symm; exact a ..
    · rw [self,r.edge_self]
    · rw [r.edge_swap,r.edge_lt _ _ h,e _ _ h,a,eq_neg_iff_add_eq_zero]
      exact (c.trans t x i j i hi hj hi).symm.trans self
  refine ⟨z,(r.cycle_one _).mpr ?_,eq⟩
  intro T _ t x i j k hi hj hk
  rw [← eq,← eq,← eq]
  exact c.trans ..

include r in
lemma solve (van : Subsingleton (A.cx.H 1)) (c : Cocycle g test) :
    ∃ b : Local g test, ∀ {T : Type} [CommRing T] t (x : Sp T ⟶ X) i j hi hj,
      c.val t x i j hi hj = b.val t x j hj - b.val t x i hi := by
  obtain ⟨z,hz,e⟩ := r.exists_edge c
  obtain ⟨w,d⟩ := (Cx.bdry_iff (i := 0) (j := 1) rfl _).mp (Cx.exact_iff.mp van _ hz.neg)
  refine ⟨r.node w, fun t x i j hi hj => ?_⟩
  rw [← neg_sub, ← r.edge_d, d,map_neg,neg_neg]
  exact e ..

variable {p : ℕ}

lemma comparison (a : ReadRule g alg A) (b : ReadRule g (WC p) B)
    (f : A.Hom B) (q : f.map.Qiso)
    (nat : ∀ {T : Type} [CommRing T] t (x : Sp T ⟶ X) s h z,
      b.eval t x s h (f.app s z) = a.eval trivial x s h z) :
    Comparison p g := by
  constructor
  · intro c hc
    obtain ⟨z,e⟩ := b.exists_node c
    have hz : B.cx.Cycle z := by
      rw [b.cycle_zero]
      intro T _ t x i j hi hj
      rw [e,e]
      exact hc t x i j hi hj
    obtain ⟨w,hw,d⟩ := (f.map.H_surj_iff _).mp (q _).2 z hz
    obtain ⟨n,d⟩ := (Cx.bdry_iff (i := -1) (j := 0) rfl _).mp d
    rw [B.no_neg.elim n 0,map_zero] at d
    refine ⟨a.node w,(a.cycle_zero _).mp hw,fun t x i hi => ?_⟩
    rw [← e, ← sub_eq_zero.mp d.symm]
    dsimp only [node]
    rw [f.coord_map,nat]
  · intro c
    obtain ⟨z,hz,e⟩ := b.exists_edge c
    obtain ⟨w,hw,d⟩ := (f.map.H_surj_iff _).mp (q _).2 z hz
    obtain ⟨n,d⟩ := (Cx.bdry_iff (i := 0) (j := 1) rfl _).mp d
    refine ⟨a.cycle w hw,b.node n,fun t x i j hi hj => ?_⟩
    have eq : b.edge t x i j hi hj (f.map.f 1 w) = (a.cycle w hw).val trivial x i j hi hj := by
      change _ = a.edge _ _ _ _ _ _ w
      unfold edge
      split
      · rw [AddMonoidHom.comp_apply,f.coord_map,nat]; rfl
      split
      · rw [AddMonoidHom.neg_apply,AddMonoidHom.comp_apply,f.coord_map,nat]; rfl
      · rfl
    rw [e,← neg_sub,← b.edge_d,d,map_sub,eq]
    abel

end ReadRule
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA
