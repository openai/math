module
public import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Spread

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet OAI.NumberTheory.HeckeWeil.AR LitMult

namespace Market
variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a} (S : Market M)
variable {N : ℕ}

/-- Suitable lower bound on widths. -/
private def base : ℕ := max 100000 ⌈S.b / δ⌉₊

private lemma large (h : S.base ≤ N) : 100000 ≤ N :=
  (le_max_left ..).trans h

private lemma pos_width (h : S.base ≤ N) : 0 < (N:ℚ) := by
  have := S.large h
  exact_mod_cast (by omega : 0 < N)

private lemma far (h : S.base ≤ N) : S.b ≤ δ*N :=
  (div_le_iff₀' δ_pos).mp (Nat.ceil_le.mp ((le_max_right ..).trans h))

/-- Common price inequality used below. -/
private lemma gain {e : ℚ} (he : 1 ≤ e) :
    (e:ℝ)/5 ≤ (1-(δ:ℝ))*e - 2*S.η := by
  have hr : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have ep : S.η ≤ returnPrecision * e :=
    mul_le_mul_of_nonneg_left ((min_le_left ..).trans hr) returnPrecision_pos.le
  have n : 1/5 ≤ 1-(δ:ℝ)-2*returnPrecision := by
    rw [returnPrecision, show 300 = 100+100+100 from rfl, pow_add, pow_add]
    norm_num [δ]
  have : 0 ≤ (e:ℝ) := by linarith
  linear_combination 2*ep + (e:ℝ)*n

variable {p q : Post a}

private def budgetMove (tw : p.Twin q) {e d w z : ℚ}
    (he : 0 < e) (hd : 2*e < d) (hw : d < w) (hz : d < z) : S.Move where
  p := p
  q := q
  twins := tw
  e := e
  w := w
  z := z
  w' := w-d
  z' := z-d
  pos := he
  posW' := sub_pos.mpr hw
  posZ' := sub_pos.mpr hz
  decW := by linarith
  decZ := by linarith
  room := by
    rw [sub_sub_cancel, sub_sub_cancel, ← add_div, ← two_mul]
    exact (div_lt_one (by linarith)).mpr hd

variable [W.Zonal]

private def Best (p : Post a) (N : ℕ) (z : ℕ × ℝ) : Prop :=
  M.Cheap S.R S.c p N z.1 (S.H p z.1 z.2) ∧
  ∀ {e : ℚ} {d : ℕ}, 1 ≤ e → d < z.1 → d ≤ 4*e →
    S.H p (↑z.1 - d) (z.2 - e/10) = ⊥

private def pick (p : Post a) (N) :=
  Classical.epsilon (S.Best p N)

private def cut (p : Post a) (N) :=
  S.H p (S.pick p N).1 (S.pick p N).2

variable [BackAPI] [Coh.FlagLattice] [PacketAPI]
variable [T.Laws] [M.Laws] [M.Action] [M.Energy] [M.Transfer]
variable [AlignAPI] [M.Restores] [Arithmetic] [WallGeometry]

private lemma best (tw : p.Twin S.r) (h : S.base ≤ N) : S.Best p N (S.pick p N) := by
  apply Classical.epsilon_spec
  let L := 2*N
  have large : S.base ≤ L := h.trans (by dsimp [L]; omega)
  let prices : Set ℝ := {y | ∃ (m : ℕ) (s : ℝ), 0 < m ∧ m ≤ L ∧
    S.H p m s ≠ ⊥ ∧ y = s - m/100}
  have start : β*L - L/100 ∈ prices := by
    have l := S.pos_width large
    refine ⟨L,β*L,by exact_mod_cast l,le_rfl,?_,rfl⟩
    simpa only [offer, Rat.cast_natCast] using S.offer_ne_bot tw l (S.far large)
  have pos {m : ℕ} {s : ℝ} (l : 0 < m) (ne : S.H p m s ≠ ⊥) : 0 < s :=
    lt_of_not_ge (fun h => ne (S.dead p (by positivity) h))
  have bdd : BddBelow prices := by
    refine ⟨-L/100, ?_⟩
    rintro _ ⟨m,s,l,u,ne,rfl⟩
    have : (m:ℝ) ≤ L := by exact_mod_cast u
    linarith [pos l ne]
  obtain ⟨_,⟨m,s,l,u,ne,rfl⟩,low⟩ := exists_lt_of_csInf_lt
    (show prices.Nonempty from ⟨_,start⟩)
    (lt_add_of_pos_right _ (show (0:ℝ) < 1/100 by norm_num))
  have bound : s - m/100 ≤ -(N:ℝ)/100 := by
    have big : (100000:ℝ) ≤ N := by exact_mod_cast S.large h
    refine low.le.trans ((add_le_add_left (csInf_le bdd start) _).trans ?_)
    dsimp [L, β]
    push_cast
    linarith
  have pm : 0 < (m:ℚ) := by positivity
  have nm : (N:ℝ) ≤ m := by linarith [pos l ne]
  refine ⟨(m,s), ⟨S.regular p pm s, l, by exact_mod_cast nm, u, ne, ?_⟩, ?_⟩
  · exact (S.cost_le p pm s).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show s ≤ m by linarith) S.pos.le) (Cut.len_nonneg _))
  · intro e d he lt dep
    change d < m at lt
    by_contra bad
    have new : (s - e/10) - (m-d:ℕ)/100 ∈ prices := by
      refine ⟨m-d, _, by omega, by omega, ?_, rfl⟩
      rw [Nat.cast_sub lt.le]
      exact bad
    have up := csInf_le bdd new
    rw [Nat.cast_sub lt.le] at up
    have a : (1:ℝ) ≤ e := by exact_mod_cast he
    have b : (d:ℝ) ≤ 4*e := by exact_mod_cast dep
    linarith

private lemma pair (tp : p.Twin S.r) (tq : q.Twin S.r) (tw : p.Twin q)
    {N N' : ℕ} (h : S.base ≤ N) (h' : S.base ≤ N') :
    M.Stripe S.c p q (S.pick p N).1 (S.pick q N').1 (S.cut p N) (S.cut q N') 1 := by
  have a := S.best tp h
  have b := S.best tq h'
  have l : 3 < (S.pick p N).1 := by have := a.1.lower; have := S.large h; omega
  have l' : 3 < (S.pick q N').1 := by have := b.1.lower; have := S.large h'; omega
  let m := S.budgetMove tw (e := 1) (d := ↑(3:ℕ))
    (w := (S.pick p N).1) (z := (S.pick q N').1)
    zero_lt_one (by norm_num) (by exact_mod_cast l) (by exact_mod_cast l')
  refine m.align ?_ (a.2 le_rfl l (by norm_num)) (b.2 le_rfl l' (by norm_num))
  unfold Move.Pays
  rw [show m.e = 1 from rfl]
  linarith [S.gain le_rfl]

private lemma compare (tp : p.Twin S.r) (tw : p.Twin q) {n N : ℕ}
    (h : S.base ≤ n) (le : n ≤ N) :
    M.Stripe S.c p q (S.pick p N).1 n (S.cut p N) (S.offer q n) (n/100000) := by
  have a := S.best tp (h.trans le)
  let e : ℚ := n/100000
  let d := ⌈3*e⌉₊
  have he : 1 ≤ e := by
    have : (100000:ℚ) ≤ n := by exact_mod_cast S.large h
    dsimp [e]; linarith
  have dep : (d:ℚ) ≤ 4*e :=
    (Nat.ceil_lt_add_one (show 0 ≤ 3*e by linarith)).le.trans (by linarith)
  have hd : 2*e < d := lt_of_lt_of_le (by linarith) (Nat.le_ceil (3*e))
  have lt : (d:ℚ) < n := dep.trans_lt (by dsimp [e] at *; linarith)
  have l : d < (S.pick p N).1 :=
    (show d < n by exact_mod_cast lt).trans_le (le.trans a.1.lower)
  let m := S.budgetMove tw (show 0 < e by linarith) hd
    (w := (S.pick p N).1) (by exact_mod_cast l) lt
  refine m.align ?_ (a.2 he l dep) (S.dead q m.posZ' le_rfl)
  unfold Move.Pays
  rw [show m.e = e from rfl]
  have g := S.gain he
  dsimp [β,e] at *
  push_cast at *
  linarith

private lemma found {f k l h} (t : List.Pairwise Post.Twin [S.r,f,k,l,h]) :
    M.Propagated S.v S.R S.c f k l h := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at t
  obtain ⟨⟨rf,rk,rl,rh⟩,⟨fk,fl,fh⟩,⟨kl,kh⟩,_⟩ := t
  exact ⟨{
    n₀ := S.base
    low n := S.offer l n
    high n := S.offer h n
    final := S.cut f
    key := S.cut k
    mF N := (S.pick f N).1
    mK N := (S.pick k N).1
    pos := S.large le_rfl
    lo_adm n := S.offer_admissible rl.symm (S.pos_width n) (S.far n)
    hi_adm n := S.offer_admissible rh.symm (S.pos_width n) (S.far n)
    final_cheap n := (S.best rf.symm n).1
    key_cheap n := (S.best rk.symm n).1
    key_final := S.pair rk.symm rf.symm fk.symm
    key_low := S.compare rk.symm kl
    key_high := S.compare rk.symm kh
    final_low := S.compare rf.symm fl
    final_high := S.compare rf.symm fh
    }⟩

end Market

public theorem propagationThm
    [BackAPI] [Coh.FlagLattice] [PacketAPI] [AlignAPI] [Arithmetic] [WallGeometry] :
    PropagationThm := by
  constructor
  intro T _ _ _ _ M _ _ _ _ _
  refine ⟨max 1 (wallCost T.E / Market.δ), ?_⟩
  rintro R hR v weight ext c r f k l h t ⟨b,X,entry⟩
  obtain ⟨rp,cost⟩ := max_le_iff.mp hR
  have bound := (div_le_iff₀ (by exact_mod_cast Market.δ_pos)).mp cost
  exact Market.found ⟨v,weight,ext,R,zero_lt_one.trans_le rp,bound,c,r,b,X,entry⟩ t

end OAI.NumberTheory.BSD.RADCOM.Mix
