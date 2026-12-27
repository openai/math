module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Plane.Plane

/-! # A grid splice

We work at arbitrary grid size ℓ, with cells spaced 2M along each axis.
A track (= one exterior rail) has an owner cell and slot; take its axis
line of ℓ cells containing the owner. Give each cell on this line one
catalyst for this track (exactly enough by the assumed cardinalities).
They run end to end, touching at joints. We divide the track at the
joint just after the owner, obtaining two half-lines. Thus we can bring in
two separate bits on this track, one from each side; they will be the
endpoints of the old rail.

* Wiring is purely by assignment of bits (projections).
* Closing the catalyst identities uniquely determines the state.
* Exterior bits live at the two exterior joints; state bits live at
  joints too (inner end of each catalyst on that half-line).
  Thus to evaluate pmux kernels we need communication from cut joints
  to owner centers, of length M per bit. Layer evaluations are free if
  paid for in local layer costs already.
* This leaves the cost of bringing exterior rail endpoints in to
  exterior joints. A Euclidean distance bound critical for the saving:
  we lose only the usual transverse detour, small enough if the track
  grid is a small fraction of the outer radius. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section

open BSD.H
namespace Splice.Impl

variable {Cell Slot CatSlot : Type} {k ℓ : ℕ}

structure Grid (Cell Slot CatSlot : Type) (k ℓ : ℕ) where
  pos : Cell ≃ (Fin k → Fin ℓ)
  slot : CatSlot ≃ Fin ℓ × Slot

abbrev Track (k : ℕ) (Cell Slot : Type) := Fin k × Cell × Slot
abbrev CatIx (k : ℕ) (Cell CatSlot : Type) := Fin k × Cell × CatSlot

namespace Grid

variable (G : Grid Cell Slot CatSlot k ℓ)

def atCell (i : Fin k) (c : Cell) (j : Fin ℓ) :=
  G.pos.symm (Function.update (G.pos c) i j)

def cut (t : Track k Cell Slot) : ℕ := (G.pos t.2.1 t.1).val + 1

theorem cut_le (t) : G.cut t ≤ ℓ := (G.pos t.2.1 t.1).isLt

/-- Assigning catalysts to tracks: exchange "where is the owner"
and "where is the catalyst" coordinates. -/
def assign : Track k Cell Slot × Fin ℓ ≃ CatIx k Cell CatSlot where
  toFun
    | ((i,c,s),j) => (i, G.atCell i c j, G.slot.symm (G.pos c i,s))
  invFun
    | (i,c,a) => ((i, G.atCell i c (G.slot a).1,(G.slot a).2), G.pos c i)
  left_inv := by
    rintro ⟨⟨i,c,s⟩,j⟩
    simp [atCell]
  right_inv := by
    rintro ⟨i,c,a⟩
    simp [atCell]

/-! ## The line operation -/

variable (x : Rail k (Cell × Slot)) (z : State k Cell CatSlot)

def joint (t : Track k Cell Slot) : Bool → ℕ → Bool
  | false, n =>
      if h : 0 < n ∧ n ≤ ℓ then z (G.assign (t,⟨n-1,by omega⟩))
      else x t.1 false t.2
  | true, n =>
      if h : n < ℓ then z (G.assign (t,⟨n,h⟩))
      else x t.1 true t.2

theorem copies (t : Track k Cell Slot) (b n) :
    Copies (fun x z => G.joint x z t b n) := by
  cases b <;> simp only [joint] <;> split
  all_goals first | exact Or.inr ⟨_,fun _ _ => rfl⟩ | exact Or.inl ⟨_,_,_,fun _ _ => rfl⟩

def side (t : Track k Cell Slot) (j : Fin ℓ) :=
  decide (G.cut t ≤ j.val)

/-- Valid half-line joints. -/
def Valid (t : Track k Cell Slot) : Bool → ℕ → Prop
  | false, n => n ≤ G.cut t
  | true, n => G.cut t ≤ n ∧ n ≤ ℓ

theorem tip_valid (t) (j : Fin ℓ) (b : Bool) :
    G.Valid t (G.side t j) (j.val + b.toNat) := by
  by_cases h : G.cut t ≤ j.val <;> cases b <;> simp [side,h,Valid] <;> omega

theorem cut_valid (t b) : G.Valid t b (G.cut t) := by
  cases b <;> simp [Valid,G.cut_le]

def endBit (a : CatIx k Cell CatSlot) (b : Bool) :=
  let p := G.assign.symm a
  G.joint x z p.1 (G.side p.1 p.2) (p.2.val + b.toNat)

def reset : State k Cell CatSlot :=
  fun a =>
    let p := G.assign.symm a
    x p.1.1 (G.side p.1 p.2) p.1.2

theorem joint_reset {t b n} (h : G.Valid t b n) :
    G.joint x (G.reset x) t b n = x t.1 b t.2 := by
  cases b <;> rw [Valid] at h <;> simp only [joint] <;> split
  · simp [reset,side,show ¬ G.cut t ≤ n-1 from by omega]
  · rfl
  · simp [reset,side,h]
  · rfl

theorem reset_end (a) :
    G.endBit x (G.reset x) a false = G.endBit x (G.reset x) a true :=
  (G.joint_reset x (G.tip_valid _ _ false)).trans (G.joint_reset x (G.tip_valid _ _ true)).symm

theorem unique (h : ∀ a, G.endBit x z a false = G.endBit x z a true) :
    z = G.reset x := by
  funext a
  obtain ⟨⟨t,j⟩,rfl⟩ := G.assign.surjective a
  have c := G.cut_le t
  have l n (hn : n ≤ G.cut t) : G.joint x z t false n = x t.1 false t.2 := by
    induction n with
    | zero => simp [joint]
    | succ n ih =>
      refine Eq.trans ?_ (ih (by omega))
      simpa [endBit,side,show ¬ G.cut t ≤ n by omega] using
        (h (G.assign (t,⟨n,by omega⟩))).symm
  have r n (hn : n ≤ ℓ) : G.cut t ≤ n → G.joint x z t true n = x t.1 true t.2 := by
    induction hn using Nat.decreasingInduction with
    | self => simp [joint]
    | of_succ n hlt ih =>
      intro g
      refine Eq.trans ?_ (ih (by omega))
      simpa [endBit,side,g] using h (G.assign (t,⟨n,hlt⟩))
  by_cases e : G.cut t ≤ j.val
  · simpa [joint,reset,side,e] using r j.val j.isLt.le e
  · simpa [joint,reset,side,e,j.isLt] using l (j.val+1) (by omega)

def splice : Splice k Cell Slot CatSlot where
  old x z c i b s := G.joint x z (i,c,s) b (G.cut (i,c,s))
  cat x z c i b a := G.endBit x z (i,c,a) b
  old_proj _ _ _ _ := G.copies ..
  cat_proj _ _ _ _ := G.copies ..
  closes x := by
    refine ⟨G.reset x,fun z => ⟨fun h => G.unique _ _ (fun a => congrFun (h _ _) _),?_⟩,?_⟩
    · rintro rfl c i
      exact funext fun _ => G.reset_end ..
    · intro c
      exact funext fun _ => funext fun _ => funext fun _ => G.joint_reset x (G.cut_valid ..)

/-! ## Positions and formats -/

variable (m : ℝ)

def center (c : Cell) : Plane k :=
  fun i => (2*((G.pos c i).val:ℝ)+1-ℓ)*m

def point (t : Track k Cell Slot) (n : ℕ) : Plane k :=
  Function.update (G.center m t.2.1) t.1 ((2*(n:ℝ)-ℓ)*m)

theorem tip (t : Track k Cell Slot) (j : Fin ℓ) (b : Bool) :
    G.point m t (j.val + b.toNat) = G.center m (G.atCell t.1 t.2.1 j) + ray m t.1 b := by
  ext i
  by_cases e : t.1 = i
  · subst i
    cases b <;> simp [point,center,atCell] <;> ring
  · simp [point,center,atCell,e,Ne.symm e]

theorem cut_pos (t) :
    G.point m t (G.cut t) = G.center m t.2.1 + ray m t.1 true := by
  simpa [cut,atCell] using G.tip m t (G.pos t.2.1 t.1) true

def edge (t : Track k Cell Slot) (b : Bool) := G.point m t (if b then ℓ else 0)

def state_pos (a : CatIx k Cell CatSlot) :=
  let p := G.assign.symm a
  G.point m p.1 (if G.side p.1 p.2 then p.2.val else p.2.val+1)

variable [Fintype Cell] [Fintype Slot] [Fintype CatSlot] {Y : Type}

abbrev Config (k : ℕ) (Cell Slot CatSlot Y : Type) :=
  Rail k (Cell × Slot) × State k Cell CatSlot × (Cell → Y)

def outside : Format (Plane k) (Rail k (Cell × Slot)) :=
  Format.pi fun i => Format.pi fun b => Format.legs fun s => G.edge m (i,s) b

def space (Y : Type) : Format (Plane k) (Config k Cell Slot CatSlot Y) :=
  (G.outside m).prod ((Format.legs (G.state_pos m)).prod (Format.legs (G.center m)))

theorem joint_local {t b n} (h : G.Valid t b n) :
    (G.space m Y).Local (G.point m t n) fun a => G.joint a.1 a.2.1 t b n := by
  have c := G.cut_le t
  intro a a' ha
  cases b <;> rw [Valid] at h <;> simp only [joint] <;> split
  · apply ha.2.1
    simp [state_pos,side,show ¬ G.cut t ≤ n-1 by omega, show n-1+1 = n by omega]
  · have e : n = 0 := by omega
    subst n
    exact ha.1 _ _ _ rfl
  · apply ha.2.1
    simp [state_pos,side,h]
  · have e : n = ℓ := by omega
    subst n
    exact ha.1 _ _ _ rfl

theorem cat_local (a : CatIx k Cell CatSlot) (b) :
    (G.space m Y).Local (G.center m a.2.1 + ray m a.1 b)
      (fun q => G.endBit q.1 q.2.1 a b) := by
  obtain ⟨⟨t,j⟩,rfl⟩ := G.assign.surjective a
  simp only [endBit,Equiv.symm_apply_apply]
  convert G.joint_local m (G.tip_valid t j b) using 1
  exact (G.tip ..).symm

/-! ## Cheapness -/

variable [Fintype Y]
  (pmux : Cell → Rail k Slot → Y → ℚ)
  {f : Cell → Y × Rail k CatSlot → ℚ} {p : Cell → ℝ}
  (h : ∀ c, Cheap (catFmt Y k CatSlot m) (p c) (f c))

include h in
theorem layers :
    Cheap (G.space m Y) (∑ c, p c)
      (fun q => ∏ c, f c (q.2.2 c, G.splice.cat q.1 q.2.1 c)) := by
  apply Cheap.prod
  intro c
  have hc := (h c).map (G.center m c + ·) zero_le_one (by simp)
  rw [one_mul] at hc
  apply hc.pre
  intro r a b ha r' e
  rw [catFmt_agrees]
  constructor
  · rintro rfl
    exact ha.2.2 c (by simpa using e)
  · rintro i d rfl
    subst r
    exact funext fun t => G.cat_local m (i,c,t) d ha

abbrev Labels (k : ℕ) (Cell Slot : Type) := Track k Cell Slot × Bool

def count (k : ℕ) (Cell Slot : Type) [Fintype Cell] [Fintype Slot] : ℝ :=
  2 * (k:ℝ) * (Fintype.card Cell * Fintype.card Slot)

omit [Fintype CatSlot] [Fintype Y] in
theorem sum_bound {l : Labels k Cell Slot → ℝ} {d : ℝ} (hl : ∀ i, l i ≤ d) :
    ∑ i, l i ≤ count k Cell Slot * d := by
  apply (Finset.sum_le_sum (fun i _ => hl i)).trans
  simp [Labels,Track,count]
  exact le_of_eq (by ring)

theorem mux (hm : 0 ≤ m) :
    Cheap (G.space m Y) (count k Cell Slot * m)
      (fun q => ∏ c, pmux c (G.splice.old q.1 q.2.1 c) (q.2.2 c)) := by
  refine (Cheap.network (G.center m) _
    (fun i : Labels k Cell Slot => G.point m i.1 (G.cut i.1))
    (fun i => G.center m i.1.2.1) (W:=fun _ => Bool) (fun _ => 1)
    (fun i q => G.joint q.1 q.2.1 i.1 i.2 (G.cut i.1)) (by simp)
    (fun i => G.joint_local m (G.cut_valid ..)) ?_).mono ?_
  · intro c a b ha msg
    exact congrArg₂ _ (funext fun i => funext fun d => funext fun s =>
      msg ((i,c,s),d) rfl) (ha.2.2 _ rfl)
  · apply sum_bound
    intro i
    have eq := Plane.add_left (G.center m i.1.2.1) (ray m i.1.1 true) 0
    simp [abs_of_nonneg hm] at eq
    simp [G.cut_pos,eq]

variable [DecidableEq Cell] [DecidableEq CatSlot]

include h

theorem internal (hm : 0 ≤ m) :
    Cheap (G.outside m) (count k Cell Slot * m + ∑ c, p c)
      (G.splice.contract pmux f) := by
  have both := (G.mux m pmux hm).mul (G.layers m h)
  unfold space at both
  apply both.hide.congr
  intro a
  simp only [← Finset.prod_mul_distrib,contract]

theorem exterior (hm : 0 ≤ m) {r d : ℝ}
    (hd : ∀ t b, euclid (ray r t.1 b) (G.edge m t b) ≤ d) :
    Cheap (railFmt k (Cell × Slot) r)
      ((∑ c, p c) + count k Cell Slot * (m+d))
      (G.splice.contract pmux f) := by
  rw [mul_add, ← add_assoc, add_comm (∑ c, p c)]
  refine ((G.internal m pmux h hm).send id
    (fun i : Labels k Cell Slot => ray r i.1.1 i.2)
    (fun i => G.edge m i.1 i.2) (W:=fun _ => Bool) (fun _ => 1)
    (fun i a => a i.1.1 i.2 i.1.2) (by simp) ?_ ?_).mono (add_le_add le_rfl (sum_bound ?_))
  · intro i a b ha
    exact congrFun (ha _ _ rfl) _
  · intro q a b _ msg i c s
    exact msg ((i,s),c)
  · intro i
    simpa using hd i.1 i.2

end Grid

theorem shrink {S : Type} [Finite S] {r c : ℝ} (hr : 0 < r) {f : Rail k S → ℚ}
    (h : Cheap (railFmt k S r) c f) :
    RailCheap (r⁻¹ * c) f := by
  let u : Plane k → Plane k := fun x => r⁻¹ • x
  have hu : (railFmt k S r).map u = railFmt k S 1 := by
    have e (i : Fin k) (b) : u (ray r i b) = ray 1 i b := by
      ext j
      by_cases he : i = j <;> cases b <;> simp [u, he, hr.ne']
    simp [railFmt, e]
  have g := h.map u (inv_nonneg.mpr hr.le) (by simp [u,Plane.scale,abs_of_pos hr])
  rwa [hu] at g

/-! ## Distances -/

namespace Grid

variable (G : Grid Cell Slot CatSlot k ℓ)
variable {m : ℝ}

theorem center_bound (hm : 0 ≤ m) (c i) :
    |G.center m c i| ≤ m*ℓ := by
  have h : ((G.pos c i).val:ℝ) + 1 ≤ ℓ := by exact_mod_cast (G.pos c i).isLt
  rw [center,abs_mul,abs_of_nonneg hm,mul_comm m]
  apply mul_le_mul_of_nonneg_right _ hm
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (G.pos c i).val]

theorem edge_sq (hm : 0 ≤ m) (r : ℝ) (t : Track k Cell Slot) (b) :
    euclid (ray r t.1 b) (G.edge m t b)^2 ≤ (r^2 - 2*r*m*ℓ) + k*(m*ℓ)^2 := by
  have h (i) : (ray r t.1 b i - G.edge m t b i)^2 ≤
      (if t.1 = i then r^2 - 2*r*m*ℓ else 0) + (m*ℓ)^2 := by
    by_cases e : t.1 = i
    · subst i
      cases b <;> simp [edge,point] <;> exact le_of_eq (by ring)
    · simp [edge,point,e,Ne.symm e]
      obtain ⟨l,u⟩ := abs_le.mp (G.center_bound hm t.2.1 i)
      exact sq_le_sq' l u
  rw [Plane.sq]
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

theorem edge_dist (hm : 0 ≤ m) {K ε : ℝ}
    (hr : 0 < K*(ℓ:ℝ)) (h : k*m^2 ≤ 2*K*ε)
    (t : Track k Cell Slot) (b) :
    euclid (ray (K*ℓ) t.1 b) (G.edge m t b) ≤ K*ℓ - m*ℓ + ε*ℓ := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [G.edge_sq hm (K*ℓ) t b,
    sq_nonneg (euclid (ray (K*ℓ) t.1 b) (G.edge m t b) - K*ℓ),
    mul_le_mul_of_nonneg_right h (sq_nonneg (ℓ:ℝ))]

end Grid

theorem affordable {M C₀ : ℕ} {K ε N : ℝ} (hK : 0 < K) (hr : 0 < K*ℓ)
    (hε : 5*k*ε = (C₀:ℝ)⁻¹) (hm : M ≤ ε*ℓ) (hN : 0 ≤ N) (P : ℝ) :
    (K*ℓ)⁻¹ * (P + 2*k*N * (M + (K*ℓ - M*ℓ + ε*ℓ))) ≤
      budget k M C₀ ℓ (ε/K) (K*ℓ)⁻¹ N P := by
  rw [budget, inv_mul_le_iff₀ hr, mul_add (K*ℓ), mul_inv_cancel_left₀ hr.ne',
    div_eq_mul_inv (ℓ*N), ← hε]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*k*N),
    congrArg (fun x => k*N*ℓ*x) (div_mul_cancel₀ ε hK.ne')]

public theorem existence {k M C₀ : ℕ} (hk : 0 < k) (hM : 0 < M) (hC : 0 < C₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ H : ℕ, ∀ ℓ ≥ H, ∃ γ : ℝ, 0 ≤ γ ∧ Ready k M C₀ ℓ δ γ := by
  obtain ⟨ε,he,hε⟩ : ∃ ε : ℝ, 0 < ε ∧ 5*k*ε = (C₀:ℝ)⁻¹ :=
    ⟨_ / (5*k), by positivity, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨K,hK,h⟩ : ∃ K : ℝ, 0 < K ∧ k*(M:ℝ)^2 ≤ 2*K*ε :=
    ⟨k*(M:ℝ)^2/ε, by positivity, by
      rw [mul_assoc,div_mul_cancel₀ _ he.ne']; linarith [show 0 ≤ k*(M:ℝ)^2 by positivity]⟩
  obtain ⟨H,hH⟩ := exists_nat_gt ((M:ℝ)/ε)
  refine ⟨ε/K,by positivity,H, fun ℓ hl => ?_⟩
  have t := hH.trans_le (show (H:ℝ) ≤ ℓ by exact_mod_cast hl)
  have hr : 0 < K*ℓ := mul_pos hK (lt_trans (by positivity) t)
  refine ⟨(K*ℓ)⁻¹,by positivity, ?_⟩
  intro Cell Slot CatSlot _ _ _ _ _ hc hs
  let G : Grid Cell Slot CatSlot k ℓ :=
    ⟨Fintype.equivOfCardEq (by simp [hc]), Fintype.equivOfCardEq (by simp [hs])⟩
  refine ⟨G.splice,?_⟩
  intro Y _ pmux layer p hp
  have hm : 0 ≤ (M:ℝ) := by positivity
  exact Cheap.mono (shrink hr (G.exterior M pmux hp hm (G.edge_dist hm hr h)))
    (affordable hK hr hε ((div_le_iff₀' he).mp t.le) (by positivity) _)

end Splice.Impl
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
