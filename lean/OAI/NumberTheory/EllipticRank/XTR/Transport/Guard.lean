module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Forest
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

theorem lowerLeg (h : G ≤ H) {I : NSA.Obj.{0}} [Testable I] {f : I → H.R}
    (leg : Legal f) (m : ∀ i, G.Mod (f i).val) :
    Legal (fun i => G.res (f i).val) := by
  obtain ⟨g,a⟩ := leg.approxRes
  exact legal_of_approx g (by legal) (fun i => by rtrop only [a i,h,m i])

/-- Artificial penalty mimicking submodular toll on an inventory. -/
structure Guard {J : NSA.Obj.{0}} {tile : J → V.Sector} (f : v.Forest tile) where
  charge : V.Sector → G.R
  leg : Legal (fun i => charge (f.y i))
  nn {x} (h : x ∈ Set.range f.y) : 0 ≤ charge x
  peak (i) : charge (f.y i) ≤ 1
  root (j) : charge (tile j) = 0
  tight {x} (h : x ∈ Set.range f.y) (small : charge x < 1) : v.Tight x
  compare {x y} (a : x ∈ Set.range f.y) (b : y ∈ Set.range f.y)
    (c : x ⊓ y ∈ Set.range f.y) (d : x ⊔ y ∈ Set.range f.y)
    (sa : charge x < 1) (sb : charge y < 1) :
    charge (x ⊓ y) + charge (x ⊔ y) ≤ charge x + charge y

variable {v} {J : NSA.Obj.{0}} {tile : J → V.Sector}

theorem guard [Testable J] [Nonempty J] (f : v.Forest tile)
    (gap : G < H) (leg : Legal tile) (t : ∀ j, v.Tight (tile j)) :
    Nonempty (Guard v f) := by
  have := f.leg
  have : Nonempty f.I := ⟨(f.root Classical.ofNonempty).choose⟩
  obtain ⟨i,hi⟩ := Legal.exists_min (f := fun i => v.slack (f.y i)) (by legal)
  obtain ⟨j,hj⟩ := Legal.exists_max (f := fun j => v.slack (tile j)) (by legal)
  let u := max (H.res H.v⁻¹) (max (v.slack (tile j)) (-v.slack (f.y i)))
  let η := u.sqrt
  have p : 0 < η ∧ G.Tiny η.val ∧ v.slack (tile j) ≤ η^2 ∧ -(η^2) ≤ v.slack (f.y i) := by
    have h : 0 < u ∧ G.Tiny u.val ∧ v.slack (tile j) ≤ u ∧ -u ≤ v.slack (f.y i) := by
      unfold u
      rtrop only [gap,(t j).2.2,v.sl_nn (f.y i)]
    have s : 0 ≤ η ∧ η ^ 2 = max u 0 := u.sqrt_props
    rtrop only [h,s]
  obtain ⟨pos,tiny,u₁,u₂⟩ := p
  let cut x := min (v.slack x / η) 1
  let c x := G.res (cut x).val
  have lo {x} (hx : x ∈ Set.range f.y) : -η ≤ cut x ∧ cut x ≤ 1 := by
    obtain ⟨k,rfl⟩ := hx
    refine ⟨le_min ((le_div_iff₀ pos).mpr ?_) (by linarith only [pos]), min_le_right ..⟩
    rw [neg_mul,← sq]
    exact u₂.trans (hi k)
  have spec {x} (hx : x ∈ Set.range f.y) :
      G.Mod (cut x).val ∧ (cut x).val =ₐ[G.v] (c x).val ∧ 0 ≤ c x ∧ c x ≤ 1 := by
    unfold c; rtrop only [gap,lo hx,tiny]
  have unclipped {x} (hx : x ∈ Set.range f.y) (s : c x < 1) :
      cut x = v.slack x / η := by
    have e : cut x < 1 := by rtrop only [gap,s,spec hx]
    unfold cut at *
    exact min_eq_left (by grind)
  have r (i) := Set.mem_range_self (f := f.y) i
  refine ⟨⟨c,lowerLeg gap.le (f := fun i => cut (f.y i)) (by unfold cut; legal) (fun i => (spec (r i)).1),
    fun hx => (spec hx).2.2.1,fun i => (spec (r i)).2.2.2, ?_,?_,?_⟩⟩
  · intro k
    obtain ⟨l,_,e⟩ := f.root k
    have a : tile k ∈ Set.range f.y := ⟨_,e⟩
    have b : cut (tile k) ≤ η :=
      (min_le_left ..).trans ((div_le_iff₀ pos).mpr (by rw [← sq]; exact (hj k).trans u₁))
    rtrop only [gap,spec a,b,tiny]
  · rintro _ ⟨i,rfl⟩ s
    have h := f.safe i
    refine ⟨h.1,h.2,?_⟩
    have e : v.slack (f.y i) = cut (f.y i) * η :=
      (eq_div_iff pos.ne').mp (unclipped (r i) s) |>.symm
    rtrop only [gap,e,spec (r i),tiny]
  · intro x y hx hy hm hp sx sy
    have e : cut (x ⊓ y) + cut (x ⊔ y) ≤ cut x + cut y := by
      rw [unclipped hx sx,unclipped hy sy,← add_div]
      refine (add_le_add (min_le_left ..) (min_le_left ..)).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (v.sl_inf_sup ..) pos.le
    rtrop only [gap,e,(spec hx).2.1,(spec hy).2.1,(spec hm).2.1,(spec hp).2.1]

end OAI.NumberTheory.RankCircuits.XTR.Vertical
