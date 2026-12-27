module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Simulator.Elementary

/-!
# Local action

From the rational action `s.eval` of matrix families of moderate growth,
construct a local action `s.replay` of arbitrary matrix families integral
at a single finite place, factoring through residues at positive depth `t`.
Prove an image-size bound by packing, enough for low-rank error terms.

The local action is characterized by: for moderate families it comes
from `s.eval` by reduction (here expressed via `Locates`; we give the
link with pole calculus in the next file), and families differing by
`Deep` have the same action. This characterizes because of generation
(`approximate_board`); compatibility comes from `s.carries`. The rank
bound thus needs no determinant estimates; even families without
growth control have the bound locally.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Simulator

open P2 P2.H BoardMat Filter _root_.CategoryTheory CategoryTheory Limits

attribute [-simp] End.one_def End.mul_def

universe u

variable {A : Arith.{u}} [Shifts A] {K : Level} {X : Axis} {M : A.C}
variable (s : Simulator K X M)
variable {B C : BoardMat X K} {v : FPlace K} {t : ℝ}

local notation "δ" A:max K:max v:max t:max => (Arith.shiftAt A K (Place.finite v) t)

private theorem pole_deep (ht : 0 ≤ t) (h : Moderate B) (k : Deep B v t) :
    ∃ d : Depth A, (∀ r, (δ A K v r).Coprm d) ∧ Carries d (δ A K v t) (s.eval B).gen := by
  classical
  obtain ⟨b,h⟩ := h
  let p : Tariff K := (b.erase (.finite v)) ⊔ 0
  have hp : 0 ≤ p := le_sup_right
  have he : p (.finite v) = 0 := by simp [p]
  refine ⟨p.depth A, fun r => (Tariff.depth_coprm_local A hp he r).symm, ?_⟩
  rw [← Tariff.depth_single _ _ ht]
  refine s.carries hp (Finsupp.single_nonneg.mpr ht) ?_
  filter_upwards [h,k] with n h k w i j
  by_cases hw : w = .finite v
  · subst w; simpa [he] using k i j
  refine (h w i j).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  simp [p,Finsupp.erase_ne hw,hw]

theorem pole_local (h : Moderate B) (k : LocalMat B v) :
    ∃ d : Depth A, (∀ r, (δ A K v r).Coprm d) ∧ Carries d 0 (s.eval B).gen := by
  simpa using s.pole_deep le_rfl h k.deep

private theorem deep_zero (ht : 0 ≤ t) (h : Moderate B) (k : Deep B v t) :
    Locates (δ A K v t) (s.eval B).gen 0 := by
  obtain ⟨d,hd,c⟩ := s.pole_deep ht h k
  exact c.locates_zero (hd t)

private def Plays (v : FPlace K) (t : ℝ) (B : BoardMat X K) (e : End ((δ A K v t).red M)) :
    Prop :=
  ∃ C, Moderate C ∧ LocalMat C v ∧ Deep (B-C) v t ∧
    Locates (δ A K v t) (s.eval C).gen (End.coeHom e)

open Classical in
/-- Local action, for `t ≥ 0` and `LocalMat B v`. -/
def replay (v : FPlace K) (t : ℝ) (B : BoardMat X K) : End ((δ A K v t).red M) :=
  if h : ∃ e, s.Plays v t B e then h.choose else 0

variable [Bundle M]

private theorem plays (t : ℝ) (h : LocalMat B v) :
    s.Plays v t B (s.replay v t B) := by
  obtain ⟨C,mc,c,k⟩ := approximate_board t h
  obtain ⟨d,hd,cd⟩ := s.pole_local mc c
  obtain ⟨e,he⟩ := cd.exists_locates (hd t)
  have ex : ∃ e, s.Plays v t B e := ⟨End.coeEnd e,C,mc,c,k,he⟩
  rw [replay,_root_.dite_eq_left ex]; exact ex.choose_spec

private theorem unique (ht : 0 ≤ t) (h : LocalMat B v) {e}
    (he : s.Plays v t B e) : s.replay v t B = e := by
  obtain ⟨C,c,_,k,hc⟩ := s.plays t h
  obtain ⟨D,d,_,l,hd⟩ := he
  apply End.coeHom_injective
  rw [← sub_eq_zero]
  apply (hc.sub hd).unique
  rw [← RHom.gen_sub, ← s.eval_sub c d]
  exact s.deep_zero ht (c.sub d) (by simpa using l.sub k)

theorem locates_replay (ht : 0 ≤ t) (m : Moderate B) (h : LocalMat B v) :
    Locates (δ A K v t) (s.eval B).gen (End.coeHom (s.replay v t B)) := by
  obtain ⟨d,hd,c⟩ := s.pole_local m h
  obtain ⟨e,he⟩ := c.exists_locates (hd t)
  rw [s.unique ht h (e := End.coeEnd e) ⟨B,m,h,by simpa using Deep.zero,he⟩]
  exact he

theorem replay_residue (ht : 0 ≤ t) (h : LocalMat B v) (k : Deep (B-C) v t) :
    s.replay v t B = s.replay v t C := by
  have c : LocalMat C v := by simpa using h.sub (k.localMat ht)
  obtain ⟨D,m,d,l,hd⟩ := s.plays t c
  exact s.unique ht h ⟨D,m,d,by simpa using k.add l,hd⟩

theorem replay_congr (ht : 0 ≤ t) (h : LocalMat B v)
    (e : ∀ᶠ n in atTop, B n = C n) :
    s.replay v t B = s.replay v t C :=
  s.replay_residue ht h (.congr Deep.zero (e.mono fun _ he => by simp [he]))

theorem replay_zero (v : FPlace K) (ht : 0 ≤ t) :
    s.replay v t 0 = 0 := by
  apply End.coeHom_injective
  apply (s.locates_replay ht .zero .zero).unique
  rw [eval_zero, RHom.gen_zero]
  exact .zero

theorem replay_one (v : FPlace K) (ht : 0 ≤ t) :
    s.replay v t 1 = 1 := by
  apply End.coeHom_injective
  apply (s.locates_replay ht .one .one).unique
  rw [eval_one, RHom.gen_one]
  exact .id

theorem replay_deep (ht : 0 ≤ t) (h : Deep B v t) : s.replay v t B = 0 := by
  rw [← s.replay_zero v ht]
  exact s.replay_residue ht (h.localMat ht) (by simpa)

theorem replay_add (ht : 0 ≤ t) (h : LocalMat B v) (k : LocalMat C v) :
    s.replay v t (B+C) = s.replay v t B + s.replay v t C := by
  obtain ⟨D,m,d,l,p⟩ := s.plays t h
  obtain ⟨D',m',d',l',p'⟩ := s.plays t k
  refine s.unique ht (h.add k) ⟨_,m.add m',d.add d',?_,?_⟩
  · rw [add_sub_add_comm]
    exact l.add l'
  rw [s.eval_add m m', RHom.gen_add]
  exact p.add p'

theorem replay_neg (ht : 0 ≤ t) (h : LocalMat B v) :
    s.replay v t (-B) = -s.replay v t B := by
  rw [eq_neg_iff_add_eq_zero, ← s.replay_add ht h.neg h, neg_add_cancel,
    s.replay_zero v ht]

theorem replay_sub (ht : 0 ≤ t) (h : LocalMat B v) (k : LocalMat C v) :
    s.replay v t (B-C) = s.replay v t B - s.replay v t C := by
  rw [sub_eq_add_neg, sub_eq_add_neg, s.replay_add ht h k.neg, s.replay_neg ht k]

theorem replay_mul (ht : 0 ≤ t) (h : LocalMat B v) (k : LocalMat C v) :
    s.replay v t (B*C) = s.replay v t B * s.replay v t C := by
  obtain ⟨D,m,d,l,p⟩ := s.plays t h
  obtain ⟨D',m',d',l',p'⟩ := s.plays t k
  refine s.unique ht (h.mul k) ⟨_,m.mul m',d.mul d',?_,?_⟩
  · rw [show B*C-D*D' = (B-D)*C + D*(C-D') by rw [sub_mul,mul_sub]; abel]
    exact (l.mul_right k).add (l'.mul_left d)
  rw [s.eval_mul m m', RHom.gen_mul]
  exact p'.comp p

theorem replay_mul_inv (ht : 0 ≤ t) (h : UnitAt B v) :
    s.replay v t B * s.replay v t B⁻¹ = 1 := by
  rw [← s.replay_mul ht h.int h.intInv, ← s.replay_one v ht]
  exact s.replay_congr ht (h.int.mul h.intInv) h.mul_inv

theorem replay_inv_mul (ht : 0 ≤ t) (h : UnitAt B v) :
    s.replay v t B⁻¹ * s.replay v t B = 1 := by
  rw [← s.replay_mul ht h.intInv h.int, ← s.replay_one v ht]
  exact s.replay_congr ht (h.intInv.mul h.int) h.inv_mul

/-! ### Rank bound by packing -/

omit [Shifts A] in
private theorem monotone_deg {L : A.C} [Torsion L] {U V : Subobject L} (h : U ≤ V) :
    subdeg U ≤ subdeg V := BSD.SharedCat.size_mono h

omit [Shifts A] in
private theorem packing {m : ℕ} {L : A.C} [Torsion L] (a : End L)
    (g f : Fin m → End L) (h : ∀ i j, g i * f j = if i=j then a else 0) :
    m * subdeg (imageSubobject (End.coeHom a)) ≤ deg L := by
  have aux (t : Finset (Fin m)) (U : Subobject L)
      (k : ∀ i ∈ t, imageSubobject (End.coeHom (f i)) ≤ U) :
      t.card * subdeg (imageSubobject (End.coeHom a)) ≤ subdeg U := by
    induction t using Finset.induction_on generalizing U with
    | empty =>
      simpa using monotone_deg (bot_le (a := U))
    | insert i t hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have b := monotone_deg (Subobject.push_mono (End.coeHom (g i))
        (k i (Finset.mem_insert_self ..)))
      rw [← Subobject.image_comp, ← End.coeHom_mul, h, _root_.ite_eq_left rfl, subdeg_push] at b
      refine add_le_of_le_sub_left ?_
      refine le_trans b (sub_le_sub_left (ih _ ?_) _)
      refine fun j hj => le_inf (k j (Finset.mem_insert_of_mem hj)) ?_
      have ne : i ≠ j := by rintro rfl; contradiction
      rw [Subobject.image_le_kernel_iff, ← End.coeHom_mul, h, _root_.ite_eq_right ne, End.coeHom_zero]
  simpa using aux Finset.univ ⊤ (fun _ _ => le_top)

private theorem floor_pack {r d R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hd : d ≤ R)
    (p : ∀ m : ℕ, (m:ℝ)*r ≤ 1 → m*d ≤ R) :
    d ≤ 2*r*R := by
  by_contra! h
  have hd₀ : 0 < d := lt_of_le_of_lt (by positivity) h
  let k := ⌊R/d⌋₊
  have hk : (k:ℝ)*d ≤ R := (le_div_iff₀ hd₀).mp (Nat.floor_le (by positivity))
  have hs : ((k+1:ℕ):ℝ)*r ≤ 1 := by
    apply le_of_mul_le_mul_right _ hd₀
    rw [mul_right_comm, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (mul_le_mul_of_nonneg_right (add_le_add hk hd) hr).trans (by linarith)
  apply (p _ hs).not_gt
  rw [Nat.cast_add, Nat.cast_one]
  exact (div_lt_iff₀ hd₀).mp (Nat.lt_floor_add_one _)

theorem replay_rank (ht : 0 ≤ t) (h : LocalMat B v) {r : ℝ} (k : Low B r) :
    subdeg (imageSubobject (End.coeHom (s.replay v t B))) ≤
      2*r * (mass M * (δ A K v t).cost) := by
  rw [← Depth.deg_red]
  apply floor_pack k.nonneg
  · rw [← subdeg_top, ← subdeg_bot ((δ A K v t).red M)]
    exact monotone_deg bot_le
  · rw [← subdeg_top]
    exact monotone_deg le_top
  intro m hm
  obtain ⟨g,f,hg,hf,p⟩ := pack_board h k m hm
  refine packing _ (fun i => s.replay v t (g i)) (fun i => s.replay v t (f i)) ?_
  intro i j
  rw [← s.replay_mul ht (hg i) (hf j)]
  split
  · rename_i he
    exact s.replay_congr ht ((hg i).mul (hf j)) (by simpa [he] using p i j)
  · rename_i he
    rw [← s.replay_zero v ht]
    exact s.replay_congr ht ((hg i).mul (hf j)) (by simpa [he] using p i j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Simulator
