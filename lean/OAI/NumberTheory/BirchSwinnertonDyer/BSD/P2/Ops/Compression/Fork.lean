module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Chip

/-!
# Local split move

Send q=um chips across the two edges, in multiples of u.
Use the m-cell mesh and lose at most two units of u.
Each term takes at most three new basic factors (parent
correction, residual and branch correction).

* In building rows, m is comparable to interval cardinality.
* In extraction, buy all power-of-two moves m ≤ n. They
  merge for any incoming share.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

variable {s : Scale} {I K : Type} [Fintype K] {P : K → Pencil}
  {R : Type*} [CommRing R] [Algebra ℚ R] (v : Hall s I P R)
variable (d : Scene s P)

def Hall.stem (J : Node s.n) (t : Bool) :=
  v.chip (J.pay t) * v.chip (d.tree (J.kid t)) *
    v.chip (d.z t).s ^ J.emit t

variable {v}

def Burst (b : v.Ledger) (J : Node s.n) (u m loss : ℕ) (F : ℝ) : Prop :=
  Sums (fun y => ∃ l r : ℕ, l+r ≤ m ∧ m ≤ l+r + loss ∧ ∃ z,
    y = v.stem d J false ^ (u*l) * v.stem d J true ^ (u*r) * z ∧
    Covers b 0 0 F z)
    (v.chip (d.tree J) ^ (u*m))

variable {d} {J : Node s.n} {j u m : ℕ} {p : v.Ledger → Prop}

namespace Burst
variable {b : v.Ledger} {m' w w' : ℕ} {F F' : ℝ}

lemma zero : Burst d b J u 0 0 0 :=
  .term ⟨0,0,le_rfl,le_rfl,_,by simp,.one⟩

lemma mono (h : Burst d b J u m w F) (hw : w ≤ w') (hf : F ≤ F') :
    Burst d b J u m w' F' :=
  Sums.mono h fun _ ⟨_,_,a,c,_,e,s⟩ =>
    ⟨_,_,a,c.trans (Nat.add_le_add_left hw _),_,e,s.mono le_rfl le_rfl hf⟩

lemma merge (h : Burst d b J u m w F) (h' : Burst d b J u m' w' F') :
    Burst d b J u (m+m') (w+w') (F+F') := by
  rw [Burst,mul_add,pow_add]
  refine Sums.mul h h' ?_
  rintro _ _ ⟨l,r,_,_,z,rfl,c⟩ ⟨l',r',_,_,z',rfl,c'⟩
  exact ⟨l+l',r+r',by omega,by omega,z*z',by ring,by simpa using c.mul c'⟩

end Burst

private lemma stem_print (t) (σ : TSec P) (e : d.branch J t = σ.s) (q : ℕ) :
    v.Print (twist σ (s.coin q)) (v.stem d J t ^ q) := by
  rw [d.factor] at e
  have hn : d.tree (J.kid t) ≠ 0 := fun h => σ.ne (by rw [← e,h,mul_zero,zero_mul])
  obtain ⟨τ,hτ,_⟩ := (d.safe (s.slot _)).witness hn
  rw [hτ] at e
  let c : TSec P := intSec P (J.pay_pos t)
  have : σ = c * τ * (d.z t) ^ J.emit t :=
    TSec.ext (by rw [←e]; simp [c])
  rw [this,Hall.stem,hτ,← intSec_s (J.pay_pos t)]
  exact (((v.coin_print c).mul (v.coin_print _)).mul ((v.coin_print _).raise _)).repeat_pow _

section
open Real

private lemma chunk_limit {δ : ℝ}
    (hq : u*m*s.n ≤ s.t*s.D) (hu : u*mass j*s.n ≤ 2*s.t*s.D)
    (hδ : 0 ≤ δ) (h : δ*m ≤ 2) :
    (s.coin (u*m) : ℝ) * (1 + δ*s.margin j) ≤ (s.t:ℝ)^5/s.N := by
  have h₁ : (u:ℝ)*m*s.n ≤ s.t*(s.D:ℝ) := by exact_mod_cast hq
  have h₂ : (u:ℝ)*mass j*s.n ≤ 2*s.t*s.D := by exact_mod_cast hu
  rw [s.cast_coin,div_mul_eq_mul_div,div_le_div_iff₀ s.D0 s.N0,Nat.cast_mul,Scale.margin]
  calc
    _ ≤ u*m * (1 + δ*(mass j * (s.t:ℝ)^3)) * s.n := by gcongr; exact s.lo
    _ = u*m*s.n + δ*m * (u*mass j*s.n) * (s.t:ℝ)^3 := by ring
    _ ≤ (s.t:ℝ)*s.D + 2 * (2*s.t*s.D) * (s.t:ℝ)^3 := by
      refine add_le_add h₁ ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul h h₂ (by positivity) (by norm_num)) (by positivity)
    _ = (s.t + 4*(s.t:ℝ)^4) * s.D := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ s.D0.le
      linarith [le_self_pow₀ s.t1 (by decide : 4 ≠ 0),
        mul_le_mul_of_nonneg_right s.big' (show 0 ≤ (s.t:ℝ)^4 by positivity)]

private lemma small_flat {σ τ : TSec P} {B : Bend}
    (hq : u*m*s.n ≤ s.t*s.D) (hu : u*mass j*s.n ≤ 2*s.t*s.D)
    (hσ : σ.height ≤ s.margin j) (hτ : τ.height ≤ s.margin j)
    (hw : ∀ k, (σ.width k : ℝ) ≤ s.margin j)
    (hg : (B.gap:ℝ)*m ≤ 2) :
    onAxis v.i (B.flat σ τ (s.coin (u*m))) + window s.N v.C ≤ window s.N (s.t^6) := by
  have hn : 0 ≤ (B.gap:ℝ) := by exact_mod_cast B.gap_pos.le
  have h := chunk_limit hq hu hn hg
  have hc : onAxis v.i (B.flat σ τ (s.coin (u*m))) ≤ Box.ball ((s.t:ℝ)^5/s.N) := by
    refine charge_le _ (by positivity) (le_trans ?_ h) (fun k => le_trans ?_ h)
    · unfold Bend.fee; push_cast
      exact mul_le_mul_of_nonneg_left (add_le_add log_two_small.le
        (mul_le_mul_of_nonneg_left (max_le hσ hτ) hn)) (by positivity)
    · unfold TSec.widths; push_cast; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hw k) hn).trans
        (le_add_of_nonneg_left zero_le_one)) (by positivity)
  apply (add_le_add hc le_rfl).trans
  rw [window,window,Box.ball_add (by positivity) (by positivity),← add_div]
  apply Box.ball_mono (by positivity)
  rw [Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by
    linarith [(Nat.cast_le (α:=ℝ)).mpr v.le, le_self_pow₀ s.t1 (by decide : 5 ≠ 0),
      mul_le_mul_of_nonneg_right s.big' (show 0 ≤ (s.t:ℝ)^5 by positivity)]) s.N0.le

private lemma mesh_coin {a : ℚ≥0} {l : ℕ} (h : (a:ℚ)*m = l) :
    s.coin (u*m) * a = s.coin (u*l) := by
  apply Subtype.ext
  change (_ : ℚ≥0) = (_ : ℚ)
  simp [Scale.coin,← h]; ring

end

namespace Plan

variable (d) (hs : Slot s J j) (hJ : 0 < J.dia)

private lemma single (hm : 0 < m) (σ : TSec P) (e : d.tree J = σ.s)
    (t) (et : d.branch J t = σ.s) :
    Plan (3*m) p fun b => Burst d b J u m 2 3 := by
  have hx := v.chip_print σ (u*m)
  rw [← e] at hx
  refine ((hx.adjust (stem_print _ σ et _)).map ?_).mono (by omega)
  rintro b _ ⟨z,h,c⟩
  have c' := c.mono le_rfl le_rfl (by norm_num : (1:ℝ) ≤ 3)
  cases t
  · exact .term ⟨m,0,by omega,by omega,z,by simpa using h,c'⟩
  · exact .term ⟨0,m,by omega,by omega,z,by simpa using h,c'⟩

include hs hJ

lemma fork (hx : d.tree J ≠ 0) (hu : 0 < u) (hm : 0 < m)
    (hq : u*m*s.n ≤ s.t*s.D) (hc : u*mass j*s.n ≤ 2*s.t*s.D) :
    Plan (3*m) p fun b => Burst d b J u m 2 3 := by
  obtain ⟨σ,e,_⟩ := (d.safe hs).witness hx
  by_cases hL : d.branch J false = 0
  · exact single d hm σ e true (by rwa [d.split hJ,hL,zero_add] at e)
  by_cases hR : d.branch J true = 0
  · exact single d hm σ e false (by rwa [d.split hJ,hR,add_zero] at e)
  obtain ⟨x,L,hl,hw⟩ := (d.branch_safe hs hJ false).witness hL
  obtain ⟨y,R',hr,_⟩ := (d.branch_safe hs hJ true).witness hR
  obtain ⟨k,hk,S,hi,hS⟩ := mesh_interiors m hm
  choose l r le ge a b using hS
  let c : Chord P :=
    ⟨σ,x,y,by rw [←L,←R',←e,d.split hJ],_,s.coin_pos (Nat.mul_pos hu hm),k,S,hi⟩
  obtain ⟨w,eq,f⟩ := v.d.split c
  have small (i : Fin k) : v.Tiny (w i) :=
    (f i).mono (small_flat hq hc hl hr
      (fun t => hw ▸ d.width_small hs t) (Bend.gap_mesh (ge i) (a i) (b i)))
  have xpay := (v.chip_print σ (u*m)).adjust (p:=p) (v.printed σ c.r)
  let pairVal (i : Fin k) := v.d.T x (c.left i) * v.d.T y (c.right i)
  let sent (i : Fin k) := v.stem d J false ^ (u*l i) * v.stem d J true ^ (u*r i)
  have join (i : Fin k) : Plan 1 p fun b => Correction b (pairVal i) (sent i) := by
    refine ((v.printed _ _).add (v.printed _ _)).adjust ?_
    rw [show c.left i = s.coin (u*l i) from mesh_coin (a i),
      show c.right i = s.coin (u*r i) from mesh_coin (b i)]
    exact (stem_print false x L _).add (stem_print true y R' _)
  have one := many fun i => (join i).pair (tiny (small i))
  refine ((xpay.pair one).map ?_).mono (by omega)
  rintro book _ ⟨⟨z,hz,cz⟩,terms⟩
  change v.d.T σ c.r = ∑ i, pairVal i * w i at eq
  rw [Burst,e,hz,eq,Finset.sum_mul]
  refine Sums.sum fun i _ => ?_
  obtain ⟨⟨z',hz',cz'⟩,cw⟩ := terms i
  refine .term ⟨_,_,le i,ge i,z' * w i * z,by rw [hz']; simp [sent,mul_assoc],?_⟩
  convert (cz'.mul cw).mul cz using 1 <;> norm_num

lemma fork_row (hx : d.tree J ≠ 0) :
    ∃ u, u * mass j = s.row ∧
      Plan (3*mass j) p fun b => Burst d b J u (mass j) 2 3 := by
  obtain ⟨u,he⟩ : mass j ∣ s.row := s.dvd_row hs.level
  rw [mul_comm] at he
  have hu : 0 < u := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ he.symm) s.row_pos
  refine ⟨u,he.symm,fork d hs hJ hx hu (mass_pos _) ?_ ?_⟩ <;> rw [← he,s.row_mul]
  · exact Nat.le_mul_of_pos_left _ s.tpos
  · exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) s.tpos)

/-- Simultaneous availability; any incoming share m. -/
lemma bursts (hx : d.tree J ≠ 0) (hu : 0 < u)
    (hq : u*s.n*s.n ≤ s.t*s.D) :
    Plan (6*s.n) p fun b => ∀ m ≤ s.n, Burst d b J u m (2*s.t) (3*s.t) := by
  have hc : u*mass j*s.n ≤ 2*s.t*s.D :=
    calc
      _ ≤ u * (2*s.n) * s.n := by gcongr; exact hs.mass_bound
      _ = 2*(u*s.n*s.n) := by ring
      _ ≤ _ := by rw [mul_assoc _ s.t]; gcongr
  have all (a : ℕ) (ha : mass a ≤ s.n) :
      Plan (6*mass a) p fun b =>
        ∀ m < 2*mass a, Burst d b J u m (2*(a+1)) (3*(a+1:ℝ)) := by
    have base (k) (hk : mass k ≤ s.n) :=
      fork (p:=p) d hs hJ hx hu (mass_pos k) (le_trans (by gcongr) hq) hc
    induction a with
    | zero =>
      refine ((base _ ha).map ?_).mono (by omega)
      intro b _ g m hm
      change m < 2 at hm
      rcases (show m = 0 ∨ m = mass 0 by unfold mass; omega) with rfl|rfl
      · exact Burst.zero.mono (by omega) (by norm_num)
      · simpa using g
    | succ a ih =>
      have me := mass_succ a
      refine (((base _ ha).pair (ih (by omega))).map ?_).mono (by omega)
      rintro b _ ⟨g,h⟩ m hm
      rcases lt_or_ge m (mass (a+1)) with hi|hi
      · exact (h m (by omega)).mono (by omega) (by push_cast; linarith)
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
        exact (g.merge (h r (by omega))).mono (by omega) (by push_cast; linarith)
  have me : mass s.d = s.n := s.pow
  refine ((all s.d me.le).map ?_).mono (by omega)
  intro b _ g m hm
  have hl : s.d + 1 ≤ s.t := by have := s.depth; omega
  exact (g m (by have := s.npos; omega)).mono (by omega)
    (by gcongr; exact_mod_cast hl)

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
