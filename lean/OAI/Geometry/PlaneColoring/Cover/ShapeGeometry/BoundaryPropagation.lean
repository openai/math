module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.DoubleNeighbor

/-!
# Part II of the wheel neighbor test: propagate along the boundary

The point y is now a double. With the wheel labels written as 01234, choose
orientation so that y carries 1234. Vertices with labels other than 1 and 4
cannot be tied to y since their wide labels are both present there. The arc
centered at any vertex labeled 1 cannot meet y's circle, so that vertex is
near y. Propagate along a string 1-3-0-2-4 in boundary order.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

variable {H : Cover} [H.Knots] {W : Wheel H} {y : ℂ}

namespace Dial

variable (f : Dial W) {i : ℤ}

abbrev edge : Palette := {W.center, f.L 0,f.L 1}

lemma size : f.edge.card = 3 := W.sh_step_card (f.adj 0)

lemma off (n : i%5 ≠ 0) (n' : i%5 ≠ 1) : f.L i ∈ f.edgeᶜ := by
  rw [Finset.mem_compl,edge,Finset.mem_insert,pair_mem,f.label_eq,f.label_eq]
  exact not_or.mpr ⟨(f.ne i).symm, not_or.mpr ⟨n,n'⟩⟩

lemma triple : f.edgeᶜ = {f.L 2, f.L 3, f.L 4} := by
  have size' : f.edgeᶜ.card = 3 := by rw [Finset.card_compl,f.size]; decide
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    rw [Finset.mem_insert,pair_mem] at ha
    rcases ha with rfl|rfl|rfl <;> exact f.off (by decide) (by decide)
  · rw [size',Palette.card_triple] <;> exact f.label_eq.not.mpr (by decide)

lemma edge_legal (hi : i%5=1) : H.Legal (f.k i).x f.edge := by
  have l₀ : f.L 0 = f.L (i-1) := f.label_eq.mpr (by omega)
  have l₁ : f.L 1 = f.L i := f.label_eq.mpr hi.symm
  rw [edge, l₀, l₁,Finset.pair_comm]
  exact W.sh_step_legal (f.prev i)

variable [H.Good] [H.HasParity] [Tiled H]
variable (h : Challenge W y f.edge)
include h

lemma double : H.Double y :=
  h.double (f.adj 0) (W.sh_step_legal (f.adj 0)) (f.edge_legal rfl)

lemma crown : H.Crown y := by
  obtain ⟨l,_,rfl,_⟩ := f.double h
  exact l.crown

variable (one : f.L 1 ∈ H.M y)
include one

omit [H.Good] [H.HasParity] [Tiled H] in
lemma shares (n : i%5 ≠ 0) : f.L i ∈ H.M y := by
  by_cases hi : i%5=1
  · exact (f.label_eq (j:=1)).mpr hi |>.symm ▸ one
  exact h.legal.subset (f.off n hi)

lemma not_tie (n : i%5 ≠ 1) (n' : i%5 ≠ 4) : dist y (f.k i).x ≠ 1 := by
  have c := f.crown h
  have w : (f.k i).R ⊆ H.M y := by
    rw [f.R]
    intro a ha
    rcases pair_mem.mp ha with rfl|rfl <;> exact f.shares h one (by omega)
  have not_n : ¬ (f.k i).P ⊆ H.M y :=
    fun g => h.absent c (g (W.sh_center _))
  intro d
  rcases (CTie.mk c (f.k i).crown d).cases_table with q|t|t|s|s
  · exact q.right_w w
  · exact not_n t.right_sub
  · exact t.not_double (f.double h)
  · exact s.not_double (f.double h)
  · exact not_n s.left_sub

lemma start (hi : i%5=1) : dist y (f.k i).x < 1 := by
  apply (h.miss (f.edge_legal hi) _).2
  rintro ⟨u,t,d⟩
  rcases (f.k i).arc.body_or_tip t with body|⟨b,rfl⟩
  · rcases (f.k i).sh_radial body d (W.sh_label _)
      (f.shares h one (by omega)) with e|two
    · exact h.ne _ e.symm
    · exact (h.lt (f.idx i)).ne two
  · have neighbors : Two (f.k i) (f.k (i-1)) (f.k (i+1)) :=
      ⟨f.prev _, f.adj _,fun e =>
        (f.label_eq (i:=i-1) (j:=i+1)).not.mpr (by omega) (W.sh_label_eq e)⟩
    change dist ((f.k i).tip b) y = 1 at d
    rw [dist_comm] at d
    rcases neighbors.tips b with e|e
    · rw [e] at d; exact f.not_tie h one (by omega) (by omega) d
    · rw [e] at d; exact f.not_tie h one (by omega) (by omega) d

lemma step {a b : ℤ} (known : ∀ j : ℤ, j%5=a → dist y (f.k j).x ≤ 1)
    (ab : (b-2)%5=a) (nb : b ≠ 1) :
    ∀ i : ℤ, i%5=b → dist y (f.k i).x ≤ 1 := by
  rintro i rfl
  have near : dist y (f.k (i-2)).x < 1 := by
    by_cases s : (i-2)%5=1
    · exact f.start h one s
    exact lt_of_le_of_ne (known _ (by omega)) (f.not_tie h one s (by omega))
  have adj := f.prev (i-1)
  rw [show i-1-1=i-2 by omega] at adj
  exact (f.k (i-1)).sh_near (W.sh_label _) (f.shares h one (by omega))
    adj.mem near (f.prev i).symm.mem

lemma inside : y ∈ W.K := by
  let P (a : ℤ) := ∀ j : ℤ, j%5=a → dist y (f.k j).x ≤ 1
  have p1 : P 1 := fun _ hj => (f.start h one hj).le
  have p3 : P 3 := f.step h one p1 rfl (by decide)
  have p0 : P 0 := f.step h one p3 rfl (by decide)
  have p2 : P 2 := f.step h one p0 rfl (by decide)
  have p4 : P 4 := f.step h one p2 rfl (by decide)
  apply W.disk_test.mpr
  intro i
  obtain ⟨j,rfl⟩ := f.surjective i
  suffices P (j%5) from this j rfl
  rcases show j%5=0 ∨ j%5=1 ∨ j%5=2 ∨ j%5=3 ∨ j%5=4 by omega with
    e|e|e|e|e <;> rw [e] <;> assumption

omit one in
lemma clash : f.L 1 ∉ H.M y :=
  fun one => h.outside (f.crown h) (f.inside h one)

omit one in
lemma impossible : False := by
  have c := f.crown h
  have flip : Challenge W y (f.reverse 1).edge := by
    have : (f.reverse 1).edge = f.edge := by
      change ({W.center,f.L 1,f.L 0}:Palette) = _
      rw [Finset.pair_comm]
    rw [this]; exact h
  have no : f.L 0 ∉ H.M y := (f.reverse 1).clash flip
  have ss : f.edge ⊆ H.outside y := by
    intro a ha
    apply mem_outside.mpr
    rw [edge,Finset.mem_insert,pair_mem] at ha
    rcases ha with rfl|rfl|rfl
    · exact h.absent c
    · exact no
    · exact f.clash h
  have := Finset.card_le_card ss
  rw [f.size,c.outside_card] at this
  omega

end Dial

variable [H.Good] [H.HasParity] [Tiled H]

theorem neighbor (W : Wheel H) {i} (five : W.period = 5)
    (legal : H.Legal y (W.triple i)) (exposed : H.Exposed y (W.triple i))
    (no : y ∉ interior W.K) : ∀ x ∈ W.K, 1 ≤ dist y x := by
  intro x hx
  by_contra! near
  let f := Dial.forward five (i-2)
  have e : f.edgeᶜ = W.triple i := by
    rw [f.triple]
    change {W.label (i-2+2), W.label (i-2+3), W.label (i-2+4)} = _
    rw [show i-2+2=i by omega, show i-2+3=i+1 by omega, show i-2+4=i+2 by omega]
    rfl
  rw [← e] at legal exposed
  exact f.impossible ⟨f.size,Finset.mem_insert_self ..,legal,exposed,no,_,hx,near⟩

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
