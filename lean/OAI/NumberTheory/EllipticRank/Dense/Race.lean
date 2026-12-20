module
public import OAI.NumberTheory.EllipticRank.Dense.Sweep
public import OAI.NumberTheory.EllipticRank.Dense.Path

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense.Runner
open NSA.Dense Growth

section Numeric
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Score normalization denominator. -/
def den (b n d : K) := (n-2)*(n-3)*(b+20*d)

private lemma faster {u v s t p q : K} (hs : 0 < s) (ht : 0 < t) (hp : 0 < p)
    (pos : 0 < u/s) (scale : t * p < s * q) (speed : q*u ≤ p*v) :
    u/s < v/t := by
  rw [div_lt_div_iff₀ hs ht]
  rw [div_pos_iff_of_pos_right hs] at pos
  rw [← mul_lt_mul_iff_right₀ hp]
  linarith only [mul_lt_mul_of_pos_right scale pos,mul_le_mul_of_nonneg_left speed hs.le]

private lemma cost_pos {b n d : K} (hb : 100 ≤ b) (hn : 100 ≤ n) (hd : 0 ≤ d) :
    0 < den b n d := by
  unfold den
  have : 0 < n-2 := by linarith
  have : 0 < n-3 := by linarith
  have : 0 < b := by linarith
  positivity

private lemma peel_num {b d u v : K} (hb : 100 ≤ b) (hd : 0 ≤ d) (db : 100*d ≤ b)
    (pos : 0 < u / den b b (d+1)) (speed : 4*u ≤ v) :
    u / den b b (d+1) < v / den b (b*2) d := by
  refine faster (cost_pos hb hb (by linarith)) (cost_pos hb (by linarith) hd) one_pos
    pos ?_ (q := 4) (by simpa)
  unfold den
  have : 0 ≤ (b-100)*b := mul_nonneg (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left db (show 0 ≤ b by linarith)]

private lemma shrink_num {b n d u v l : K} (hb : 100 ≤ b) (hd : 0 ≤ d)
    (bn : b ≤ n) (nl : n*n ≤ l)
    (pos : 0 < u / den b (n+1) d)
    (speed : (l-1) * ((n-2) * u) ≤ l*n*v) :
    u / den b (n+1) d < v / den b n d := by
  have ln : 0 < l*n := mul_pos (lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) nl)
    (by linarith)
  refine faster (cost_pos hb (by linarith) hd) (cost_pos hb (by linarith) hd) ln pos ?_
    (show ((l-1)*(n-2))*u ≤ _ by rw [mul_assoc]; exact speed)

  unfold den
  have p : 0 < 2*l-n*n+3*n-2 := by linarith [sq_nonneg n]
  rw [← sub_pos]
  convert! (mul_pos (mul_pos (show 0 < n-2 by linarith)
    (show 0 < b+20*d by linarith)) p) using 1
  ring

end Numeric

variable {R : Runner X Y} {k : ℕˢ}

@[internal] def base (k : ℕˢ) : ℕˢ := 100*(k+1)
@[internal] def width (k : ℕˢ) := base k * 2
@[internal] def shots (k : ℕˢ) := width k * width k
abbrev Coins (k : ℕˢ) := Seeds (width k) (shots k)

/-- Depth `d`, shape parameter `n`, stack `F` of arrays of letters. -/
abbrev State := ℕˢ ×ᵢ (ℕˢ ×ᵢ ★(Stack))

@[internal] def Good (k : ℕˢ) (x : State) :=
  ifst x ≤ k ∧ base k ≤ ifst (isnd x) ∧ ifst (isnd x) ≤ width k

@[internal] def budget (k d n : ℕˢ) : ℕˢ := d * width k + n

@[internal] def steps (k : ℕˢ) : ℕˢ := budget k k (base k)

/-- Path library fits. -/
structure Ready (G : Scale) (k : ℕˢ) : Prop where
  mod : G.Mod k
  cost : Testable (HFin (steps k) ⟶ᵢ Coins k)

lemma size (h : Ready G k) :
    (100 : ℝˢ) ≤ base k ∧ G.Mod (base k) ∧ G.Mod (width k) ∧ G.Mod (shots k) ∧
      G.Mod (steps k) := by
  unfold shots steps budget width base
  push_cast
  have km := h.mod
  refine ⟨by linarith [show (0 : ℝˢ) ≤ k by trop], ?_⟩
  trop

lemma coins_nonempty (k) : Nonempty (Coins k) := by
  standardize
  push_cast
  exact ⟨fun _ => (⟨0, by positivity⟩,⟨0, by positivity⟩)⟩

lemma bounded (h : Ready G k) {x} (hx : Good k x) :
    G.Mod ((ifst x : ℕˢ)) ∧ G.Mod ((ifst (isnd x) : ℕˢ)) := by
  have : ((ifst x : ℕˢ) : ℝˢ) ≤ k := hnatCast_le.mpr hx.1
  have : ((ifst (isnd x) : ℕˢ) : ℝˢ) ≤ width k := hnatCast_le.mpr hx.2.2
  trop [h.mod,size h]

lemma den_pos (h : Ready G k) {x} (hx : Good k x) :
    0 < den (G.res (base k)) (G.res ((ifst (isnd x) : ℕˢ))) (G.res ((ifst x : ℕˢ))) := by
  have : (base k : ℝˢ) ≤ (ifst (isnd x) : ℕˢ) := hnatCast_le.mpr hx.2.1
  exact cost_pos (by rtrop [size h]) (by rtrop [size h,bounded h hx])
    (by rtrop [bounded h hx])

/-- Normalized total score. -/
def merit (R : Runner X Y) (h : Ready G k) (x : State) (hx : Good k x) :=
  R.total ((ifst x : ℕˢ)) ((ifst (isnd x) : ℕˢ)) (bounded h hx).2 (isnd (isnd x)) /
    den (G.res (base k)) (G.res ((ifst (isnd x) : ℕˢ))) (G.res ((ifst x : ℕˢ)))

lemma legal_merit (R : Runner X Y) (h : Ready G k) : Legal (R.merit h) := by
  unfold merit; simp only [div_eq_mul_inv]
  change Legal (fun x hx =>
    R.total (ifst x) (ifst (isnd x)) (bounded h hx).2 (isnd (isnd x)) *
    Scale.invNZ (den (G.res (base k)) (G.res' _ (bounded h hx).2)
      (G.res' _ (bounded h hx).1)) (den_pos h hx).ne')
  unfold den
  legal

open Classical in
/-- Single step: peel at base `n`; shrink for larger `n`. -/
@[internal] def next (k : ℕˢ) (x : State) (s : Coins k) : State :=
  if ifst (isnd x) = base k then
    ipair (ifst x - 1) (ipair (width k) (twice (isnd (isnd x))))
  else
    ipair (ifst x) (ipair (ifst (isnd x)-1) (down (ifst (isnd x)-1) (isnd (isnd x)) s))

abbrev node (d n : ℕˢ) (F : Hy Stack) : State := ipair d (ipair n F)

variable {d n : ℕˢ} {F : Hy Stack}

@[simp] lemma good_mk :
    Good k (node d n F) ↔ d ≤ k ∧ base k ≤ n ∧ n ≤ width k := by simp [Good,node]

lemma mk_mod (h : Ready G k) (hx : Good k (node d n F)) : G.Mod d ∧ G.Mod n := by
  simpa [node] using bounded h hx

lemma merit_mk (h : Ready G k) (hx : Good k (node d n F)) :
    R.merit h (node d n F) hx =
      R.total d n (mk_mod h hx).2 F / den (G.res (base k)) (G.res n) (G.res d) := by
  simp [merit,node]

@[internal] def countdown (k : ℕˢ) (x : State) := budget k (ifst x) (ifst (isnd x))

@[simp] lemma countdown_mk :
    countdown k (node d n F) = budget k d n := by simp [countdown,node]

def Advances (R : Runner X Y) (h : Ready G k) (x : State) (hx : Good k x) : Prop :=
  ∃ s : Coins k, ∃ hy,
    countdown k (next k x s) < countdown k x ∧ R.merit h x hx < R.merit h (next k x s) hy

lemma adv_peel (rule : R.Rules k) (h : Ready G k)
    (hx : Good k (node (d+1) (base k) F)) (pos : 0 < R.merit h _ hx) :
    R.Advances h _ hx := by
  obtain ⟨hd,_,bw⟩ := good_mk.mp hx
  have dk : d < k := hnat_lt.mpr hd

  obtain ⟨s⟩ := coins_nonempty k
  refine ⟨s,?_⟩
  have next_eq : next k (node (d+1) (base k) F) s =
      node d (width k) (twice F) := by
    simp [next,node,show d+1-1=d by standardize; omega]
  rw [next_eq]
  have hy := (good_mk (F := twice F)).mpr ⟨dk.le,bw,le_rfl⟩
  refine ⟨hy,?_,?_⟩
  · rw [countdown_mk,countdown_mk]
    unfold budget
    rw [add_mul,one_mul]
    standardize; push_cast; omega
  · rw [merit_mk,merit_mk]
    rw [merit_mk] at pos
    have dm := (mk_mod h hy).1
    have rd : G.res (↑(d+1 : ℕˢ)) = G.res d + 1 := by push_cast; rtrop
    have rw' : G.res (width k) = G.res (base k) * 2 := by
      unfold width; push_cast; rtrop [size h]
    rw [rd] at pos
    rw [rd,rw']
    have db : (100 : ℝˢ) * d ≤ base k := by
      standardize with hd; push_cast at *; exact_mod_cast (show 100*d≤100*(k+1) by omega)
    exact peel_num (by rtrop [size h]) (by rtrop) (by rtrop [size h]) pos
      (total_twice rule dk (size h).2.1 _)

lemma adv_shrink [Flat Y] (rule : R.Rules k) (h : Ready G k) (bn : base k ≤ n)
    (hx : Good k (node d (n+1) F)) (pos : 0 < R.merit h _ hx) :
    R.Advances h _ hx := by
  obtain ⟨hd,_,nw⟩ := good_mk.mp hx
  have nw' : n < width k := hnat_lt.mpr nw
  have ne : n+1 ≠ base k := by standardize with bn; omega
  have hy (F) : Good k (node d n F) := good_mk.mpr ⟨hd,bn,nw'.le⟩
  obtain ⟨dm,nm⟩ := mk_mod h (hy F)
  obtain ⟨s,speed⟩ := total_down rule hd nm
    (size h).2.2.1 nw' (size h).2.2.2.1 (by standardize; push_cast; positivity) F
  refine ⟨s,?_⟩
  have eqn : next k (node d (n+1) F) s = node d n (down n F s) := by
    simp [next,node,ne,show n+1-1=n by standardize; omega]
  rw [eqn]
  refine ⟨hy _,?_,?_⟩
  · rw [countdown_mk,countdown_mk]
    standardize; omega
  · rw [merit_mk,merit_mk]
    rw [merit_mk] at pos
    have rn : G.res (↑(n+1 : ℕˢ)) = G.res n + 1 := by push_cast; rtrop
    rw [rn] at pos ⊢
    have b : (base k : ℝˢ) ≤ n := hnatCast_le.mpr bn
    have l : (n : ℝˢ)*n ≤ shots k := by
      unfold shots; push_cast; gcongr <;> try exact hnatCast_le.mpr nw'.le
      all_goals trop
    refine shrink_num (by rtrop [size h]) (by rtrop) (by rtrop [size h]) ?_ pos speed
    rw [← Scale.res_mul nm nm]
    rtrop [size h]

/-- If merit positive can step improving it. -/
lemma advance [Flat Y] (rule : R.Rules k) (h : Ready G k)
    (x) (hx : Good k x) (pos : 0 < R.merit h _ hx) : R.Advances h x hx := by
  obtain ⟨d,n,F,rfl⟩ : ∃ d n F, x = node d n F := by standardize; rcases x with ⟨_,_,_⟩; exact ⟨_,_,_,rfl⟩
  rcases (good_mk.mp hx).2.1.eq_or_lt with rfl | lt
  · obtain rfl | ⟨d,rfl⟩ : d = 0 ∨ ∃ m, d = m+1 := by
      standardize; cases d with
      | zero => exact .inl rfl
      | succ m => exact .inr ⟨_,rfl⟩
    · rw [merit_mk,total_zero rule,zero_div] at pos; exact (lt_irrefl _ pos).elim
    exact adv_peel rule h hx pos
  · obtain ⟨m,bm,rfl⟩ : ∃ m, base k ≤ m ∧ n = m+1 := by
      standardize with lt
      exact ⟨n-1,by omega⟩
    exact adv_shrink rule h bm hx pos

/-- All rectangle coefficients vanish if they admit catalytic recovery
from the previous bit layer and the bottom layer vanishes. -/
theorem vanish [Flat Y] (rule : R.Rules k) (h : Ready G k) (A : Hy Letter) :
    R.read k A = 0 := by
  obtain ⟨N,hN⟩ : ∃ N : Arr State (Arr (Coins k) State), ∀ x s, N x s = next k x s := by
    standardize; exact ⟨fun _ _ => _, fun x s => rfl⟩
  have := h.cost
  have := coins_nonempty k
  have := Scale.small_hFin (succMod (size h).2.2.2.2)
  have hx : Good k (node k (base k) (monoStack A)) :=
    good_mk.mpr ⟨le_rfl,le_rfl,by standardize; push_cast; omega⟩
  have npos := descend (steps k) N (countdown k) (Good k) (R.merit h)
    (fun x hx pos => by
      obtain ⟨s,hs⟩ := advance rule h x hx pos
      exact ⟨s,by rw [hN]; exact hs⟩)
    _ hx (by rw [countdown_mk]; exact le_rfl) (by legal) (by legal) (legal_merit _ _)
  have p := den_pos h hx
  simp only [node,ifst_ipair,isnd_ipair] at p
  rw [merit_mk, div_le_iff₀ p,zero_mul] at npos
  have rk := (total_init A _ (by standardize; push_cast; omega)).trans npos
  unfold Hom.rank at rk
  have eqn := Sub.dim_eq_zero.mp (le_antisymm rk (Sub.dim_nonneg _))
  ext x
  have hx : R.read k A x ∈ₕ (R.read k A).range := Hom.mem_range.mpr ⟨x,rfl⟩
  simpa [eqn] using hx

end Dense.Runner
end OAI.NumberTheory.RankCircuits.HX
