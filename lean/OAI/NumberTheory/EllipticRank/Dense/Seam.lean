module
public import OAI.NumberTheory.EllipticRank.Dense.Uri

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Marquee
variable {z : Plates true} (m : Marquee z) {s : Obs z.G} {x y : ℝˢ}

/-- Saturation by the full integer action. -/
def Full (U : (z.V 1).Sub) : Prop := ∀ M, m.paddle.Stores (m.spread U) M

variable {m} {U : (z.V 1).Sub}

lemma Full.wheel (h : m.Full U) (a) :
    (m.wheel a).image (m.spread U) ≤ m.spread U := h _

variable [SectionPage z]

lemma Full.vx (h : m.Full U) {A} (p : z.Pass x y A) :
    (z.vx x y A).image (m.reach U x) ≤ m.reach U y := by
  rw [Hom.image_le_iff]
  intro a ha
  rw [mem_reach] at ha ⊢
  rw [m.enter_vx p]
  exact h _ (Hom.mem_image_of_mem _ ha)

variable {w : ℝˢ}

lemma Full.linkUp (h : m.Full U) (hx : z.Width x) (hy : z.Width y) (hw : z.Width w)
    (e : x + y =ₐ[z.sharp.v] w) :
    (z.linkUp x y w).image ((m.reach U x).prod (m.reach U y)) ≤ m.reach U w := by
  rw [Hom.image_le_iff]; intro a ha
  obtain ⟨hl,hr⟩ := Sub.mem_prod.mp ha
  rw [Plates.linkUp,Hom.copair_apply]
  exact Sub.add_mem _ (h.vx (hx.pass hw (by trop)) (Hom.mem_image_of_mem _ hl))
    (h.vx (z.pass_cursor hx.1 hy hw (by trop)) (Hom.mem_image_of_mem _ hr))

@[trop_unfold] def Tip (x : ℝˢ) := 0 ≤ x ∧ x ≤ 1

/-- For short sections: shift to align seam with digit boundary, then read second digit. -/
lemma Full.peel (h : m.Full U) (xs : Tip x) (ys : Tip y)
    (a : (z.V x).El ⊤) (b : (z.V y).El ⊤)
    (ab : m.enter x a + m.wheel (z.cursor x) (m.enter y b) ∈ₕ m.spread U) :
    a ∈ₕ m.reach U x ∧ b ∈ₕ m.reach U y := by
  rw [mem_reach,mem_reach]
  suffices hb : m.enter y b ∈ₕ m.spread U from ⟨by
    have := (m.spread U).sub_mem ab (h.wheel (z.cursor x) (Hom.mem_image_of_mem _ hb))
    simpa only [add_sub_cancel_right] using this,hb⟩
  obtain ⟨n,e,k⟩ := z.heel xs.1 xs.2
  have hx : z.Pass x 1 (z.natMat n) := z.pass_nat (by trop) (by trop) (by trop)
  have hy : z.Pass y 1 1 :=
    (show z.Width y by trop).pass (by trop) (by trop)
  have v := h.wheel n (Hom.mem_image_of_mem _ ab)
  rw [Hom.apply_add,← Hom.comp_apply (f := m.wheel (z.cursor x)),
    ← wheel_mul,e,← m.enter_nat hx,← m.enter_inc hy,← bar_zero] at v
  have mv (c : (z.V 1).El ⊤) :
      m.wheel (base z.n) (m.bar 0 c) = m.bar 1 c := by
    rw [bar_zero,bar,move,Hom.comp_apply]
    rw [show base z.n ^ (1:ℕˢ) = base z.n by standardize; simp]

  rw [mv] at v
  obtain ⟨f,hf,ear⟩ := m.ear U m.big
  have b1 := hf (Hom.mem_image_of_mem _ v)
  rw [Hom.apply_add,ear,ear,ite_eq_right (by standardize; simp),ite_eq_left rfl,zero_add] at b1
  rw [← m.enter_inc hy,← mem_reach,reach_one]
  exact b1

lemma Full.zip (h : m.Full U) (xs : Tip x) (ys : Tip y) :
    (z.linkUp x y (x+y)).image ((m.reach U x).prod (m.reach U y)) = m.reach U (x+y) := by
  have hx : z.Width x := by trop
  have hy : z.Width y := by trop
  have hw : z.Width (x+y) := by trop
  apply le_antisymm (h.linkUp hx hy hw (by trop))
  rw [Sub.le_iff]
  intro c hc
  obtain ⟨a,rfl⟩ := (z.bij_linkUp hx hy hw (by trop)).2 c
  apply Hom.mem_image_of_mem
  apply Sub.mem_prod.mpr
  rw [mem_reach,Plates.linkUp,Hom.copair_apply,Hom.apply_add,
    m.enter_inc (hx.pass hw (by trop)),m.enter_nat (z.pass_cursor xs.1 hy hw (by trop))] at hc
  exact h.peel xs ys _ _ hc

/-- Deviation of restricted cut length from linear. -/
def lag (m : Marquee z) (U : (z.V 1).Sub) (x : ℝˢ) :=
  (m.reach U x).dim - z.G.res x * U.dim

variable (m U)

lemma lag_integer {k : ℕˢ} (wk : z.Width k) : m.lag U k = 0 :=
  sub_eq_zero.mpr (m.dim_integer U wk)

lemma lag_tip (xs : Tip x) : -U.dim ≤ m.lag U x ∧ m.lag U x ≤ U.dim := by
  have p : z.Pass x 1 1 := (show z.Width x by trop).pass (by trop) (by trop)
  have le : (z.vx x 1 1).image (m.reach U x) ≤ m.reach U 1 :=
    Hom.image_le_iff.mpr fun _ ha => (m.enter_reach U p _).mpr ha
  rw [reach_one] at le
  have g := Sub.dim_mono le
  rw [(z.vx_inc_inj p).dim_image] at g
  have h0 : 0 ≤ z.G.res x := by rtrop
  have h1 : z.G.res x ≤ 1 := by rtrop
  unfold lag
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h1 U.dim_nonneg,(m.reach U x).dim_nonneg]
  · exact (sub_le_self _ (mul_nonneg h0 U.dim_nonneg)).trans g

variable {m U}

namespace Full
variable (h : m.Full U)
include h

lemma lag_add (xs : Tip x) (ys : Tip y) :
    m.lag U (x+y) = m.lag U x + m.lag U y := by
  have zip := z.bij_linkUp (x := x) (y := y) (w := x+y)
    (by trop) (by trop) (by trop) (by trop)
  have rv : z.G.res (x+y) = z.G.res x + z.G.res y := by rtrop
  rw [lag, ← h.zip xs ys,zip.1.dim_image,Sub.dim_prod,lag,lag,rv]; ring

lemma lag_super (hx : z.Width x) (hy : z.Width y) :
    m.lag U x + m.lag U y ≤ m.lag U (x+y) := by
  have hw : z.Width (x+y) := by trop
  have rv : z.G.res (x+y) = z.G.res x + z.G.res y := by rtrop
  have le := Sub.dim_mono (h.linkUp hx hy hw (by trop))
  rw [(z.bij_linkUp hx hy hw (by trop)).1.dim_image,Sub.dim_prod] at le
  unfold lag; rw [rv]; linarith only [le]

omit h in
private lemma pathAux (xs : Tip x) :
    ∃ f : fixed ℕ ⟶ᵢ fixed ℝ, f 0 = 0 ∧ ∀ i, Tip (f i) ∧
      (f i + x = f (i+1) ∨ f i + x = f (i+1) + 1) := by
  unfold Tip at *
  standardize with xs
  let f := Nat.rec (motive := fun _ => ℝ) 0
    (fun _ y => if y+x ≤ 1 then y+x else y+x-1)
  have e i : f (i+1) = if f i+x ≤ 1 then f i+x else f i+x-1 := rfl

  refine ⟨f,rfl,fun i => ⟨?_,?_⟩⟩
  · induction i with
    | zero => exact ⟨le_rfl,zero_le_one⟩
    | succ i ih => rw [e]; split <;> constructor <;> linarith
  · change f i + x = f (i+1) ∨ f i + x = f (i+1)+1
    rw [e]; split <;> simp

/-- Lag adds on rotation orbits, is bounded, hence zero for short sections. -/
lemma no_lag_tip (xs : Tip x) : m.lag U x = 0 := by
  have l0 : m.lag U 0 = 0 := by
    simpa using m.lag_integer U (k := 0) (by push_cast; trop)
  have l1 : m.lag U 1 = 0 := by
    simpa using m.lag_integer U (k := 1) (by push_cast; trop)
  obtain ⟨f,z0,orbit⟩ := pathAux xs
  have step i : m.lag U (f (i+1)) = m.lag U (f i) + m.lag U x := by
    rw [← h.lag_add (orbit i).1 xs]
    rcases (orbit i).2 with e|e
    · rw [e]
    · rw [e,h.lag_add (orbit _).1 (by trop),l1,add_zero]
  have mf i : z.G.Mod (f i) := by trop [(orbit i).1]
  have lf : Legal (fun i => m.lag U (f i)) := by
    change Legal (fun i => (m.reach U (f i)).dim - z.G.res' (f i) (mf i) * U.dim)
    legal

  have t := slope_sandwich (a := 0) (b := 0) (c := U.dim) (d := U.dim)
    (x := m.lag U x) le_rfl (by rtrop) (by rtrop)
    (by rw [z0,l0])
    (fun i _ => by simpa using m.lag_tip U (orbit i).1)
    (fun i _ => by rw [step]; rtrop) lf
  rtrop

lemma no_lag (hx : z.Width x) : m.lag U x = 0 := by
  obtain ⟨k,lo,hi⟩ : ∃ k : ℕˢ, (k:ℝˢ) ≤ x ∧ x ≤ ((k+1:ℕˢ):ℝˢ) := by
    have p := hx.1
    standardize with p; push_cast
    exact ⟨_,Nat.floor_le p,(Nat.lt_floor_add_one _).le⟩
  push_cast at hi
  have wk : z.Width k := by trop
  have a := h.lag_super wk (y := x-k) (by trop)
  rw [m.lag_integer U wk,h.no_lag_tip (by trop),add_zero,
    show (k:ℝˢ) + (x-k) = x by ring] at a
  have b := h.lag_super hx (y := k+1-x) (by trop)
  rw [h.no_lag_tip (x := k+1-x) (by trop),add_zero,
    show x + (k+1-x) = ((k+1:ℕˢ):ℝˢ) by push_cast; ring,
    m.lag_integer U (by push_cast; trop)] at b
  exact le_antisymm b a

/-- Exact linearity at all widths. -/
lemma length (hx : z.Width x) : (m.reach U x).dim = z.G.res x * U.dim :=
  sub_eq_zero.mp (h.no_lag hx)

/-- Width split of cuts. -/
lemma splice (hx : z.Width x) (hy : z.Width y) (hw : z.Width w)
    (e : x + y =ₐ[z.sharp.v] w) :
    (z.linkUp x y w).image ((m.reach U x).prod (m.reach U y)) = m.reach U w := by
  apply Sub.eq_of_le_of_dim_ge (h.linkUp hx hy hw e)
  have eq : z.G.res w = z.G.res x + z.G.res y := by rtrop [z.sharp_ge]
  rw [(z.bij_linkUp hx hy hw e).1.dim_image,Sub.dim_prod,h.length hx,
    h.length hy,h.length hw,eq,add_mul]

end Full
end Marquee
end OAI.NumberTheory.RankCircuits.Square
