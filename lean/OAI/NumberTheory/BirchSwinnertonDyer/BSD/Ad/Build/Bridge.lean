module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Sign

/-! Bridge bound, via parity and translation. Each port compares one input bit
with an output bit at a translated address. Tensor products add the
scores, and an oppositely directed pair of ports can be dropped at
bounded cost by masking the matrix with the two equality tests. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat BSD.Flat.Envelope
open scoped _root_.Matrix Kronecker

namespace BSD.Ad.Build

variable {E K : Type} [NormedAddCommGroup E] [Field K]

/-- Bit-port mask on a matrix. Each port requires equality of local
reads at x and x+g. -/
inductive Ports (g : E) (b c : Box E) :
    Multiset E → (b.I → c.I → K) → Prop where
  | nil : Ports g b c 0 (fun _ _ => 1)
  | cons {s w x} {u : b.I → Bool} {v : c.I → Bool}
      (hu : b.fmt.Local x u) (hv : c.fmt.Local (x+g) v) (h : Ports g b c s w) :
      Ports g b c (x ::ₘ s) (fun i j => edge K (u i) (v j) * w i j)

variable {g : E} {b c b' c' : Box E}

namespace Ports
variable {s : Multiset E} {w : b.I → c.I → K}

lemma pad (h : Ports g b c s w) (x) : Ports g b c (x ::ₘ s) w := by
  simpa [edge] using cons (x := x) (u := fun _ => false) (v := fun _ => false)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) h

lemma empty (h : Ports g b c 0 w) : w = (fun _ _ => 1) := by
  generalize e : (0 : Multiset E) = s at h
  cases h with
  | nil => rfl
  | cons => simp at e

lemma peel {x} (h : Ports g b c (x ::ₘ s) w) :
    ∃ u v w', b.fmt.Local x u ∧ c.fmt.Local (x+g) v ∧ Ports g b c s w' ∧
      w = (fun i j => edge K (u i) (v j) * w' i j) := by
  generalize e : x ::ₘ s = t at h
  induction h generalizing s with
  | nil => simp at e
  | cons hu hv h ih =>
    rcases Multiset.cons_eq_cons.mp e with ⟨rfl,rfl⟩|⟨-,cs,rfl,rfl⟩
    · exact ⟨_,_,_,hu,hv,h,rfl⟩
    obtain ⟨_,_,_,a,b,h',rfl⟩ := ih rfl
    exact ⟨_,_,_,a,b,cons hu hv h',by funext; exact mul_left_comm ..⟩

lemma move (h : Ports g b c s w) (z : E) :
    Ports g (b.push (·+z)) (c.push (·+z)) (s.map (·+z)) w := by
  induction h with
  | nil => rw [Multiset.map_zero]; exact nil
  | cons hu hv _ ih =>
    rw [Multiset.map_cons]
    exact cons (hu.map _) (by rw [add_right_comm]; exact hv.map _) ih

lemma pull (h : Ports g b c s w) {i : b'.I → b.I} {j : c'.I → c.I}
    (hi : b'.fmt.Morph b.fmt i) (hj : c'.fmt.Morph c.fmt j) :
    Ports g b' c' s (fun p q => w (i p) (j q)) := by
  induction h with
  | nil => exact nil
  | @cons _ _ _ u v hu hv _ ih =>
    exact cons (u := u ∘ i) (v := v ∘ j)
      (fun _ _ h => hu (hi h)) (fun _ _ h => hv (hj h)) ih

lemma add (h : Ports g b c s w) {t r} (h' : Ports g b c t r) :
    Ports g b c (s+t) (fun i j => w i j * r i j) := by
  induction h with
  | nil => simpa using h'
  | cons hu hv _ ih =>
    simp only [Multiset.cons_add,mul_assoc]
    exact cons hu hv ih

lemma kron (h : Ports g b c s w) {t r} (h' : Ports g b' c' t r) :
    Ports g (b.prod b') (c.prod c') (s+t)
      (fun i j => w i.1 j.1 * r i.2 j.2) :=
  (h.pull Format.morph_fst Format.morph_fst).add
    (h'.pull Format.morph_snd Format.morph_snd)

end Ports

def Sends (t z : Ten E K) (M : Matrix z.I t.I K)
    (r : t.I → z.I → K) (l : z.I → t.I → K) : Prop :=
  ∀ j, (∑ᶠ i, M j i * r i j * l j i * t.val i) = z.val j

namespace Sends
omit [NormedAddCommGroup E]

variable {t z : Ten E K} {M : Matrix z.I t.I K}
    {r : t.I → z.I → K} {l : z.I → t.I → K}

lemma kron (h : Sends t z M r l)
    {t' z' : Ten E K} {M' r' l'} (h' : Sends t' z' M' r' l') :
    Sends (t*t') (z*z') (M ⊗ₖ M')
      (fun i j => r i.1 j.1 * r' i.2 j.2)
      (fun j i => l j.1 i.1 * l' j.2 i.2) := by
  let := Fintype.ofFinite t.I; let := Fintype.ofFinite t'.I
  intro j
  change (∑ᶠ i : t.I × t'.I, M j.1 i.1 * M' j.2 i.2 * _ * _ *
    (t.val i.1 * t'.val i.2)) = z.val j.1 * z'.val j.2
  rw [← h,← h',finsum_eq_sum_of_fintype,Fintype.sum_prod_type,
    finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma edge_comm (a b) : edge K a b = edge K b a := by cases a <;> cases b <;> rfl

lemma drop [CharZero K] (m : E) {u v : t.I → Bool} {a b : z.I → Bool}
    (h : Sends t z M
      (fun i j => edge K (u i) (a j) * r i j)
      (fun j i => edge K (b j) (v i) * l j i)) :
    Sends (fan m t u v) z
      (Matrix.of fun j i => M j i.1 *
        join K (xor (u i.1) (b j)) (xor (v i.1) (a j)) i.2)
      (fun i j => r i.1 j) (fun j i => l j i.1) := by
  let := Fintype.ofFinite t.I
  intro j
  change (∑ᶠ i : t.I × Bool, M j i.1 *
    join K (xor (u i.1) (b j)) (xor (v i.1) (a j)) i.2 * r i.1 j * l j i.1 *
    (t.val i.1 * phase K (u i.1) (v i.1) i.2)) = z.val j
  rw [← h, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Eq.trans _ (show M j i * r i j * l j i * t.val i *
    (edge K (u i) (a j) * edge K (v i) (b j)) = _ from ?_)
  · rw [← sew,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by simp only [phase]; ring)
  · rw [edge_comm (v i)]; ring

end Sends

def fare (d lam : ℝ) : ℝ := 4*d - lam/2 + lam^2/(2*d)

namespace Docket
variable [NormedSpace ℝ E] [NumberField K] [Places K]
variable (p : Docket E K)

def tax (g : E) := fare ‖g‖ p.lam * Real.log 2

def Claim (g : E) (R L : Multiset E) (target : ℝ) : Prop :=
  ∃ (t z : Ten E K) (M : Matrix z.I t.I K) (r : t.I → z.I → K) (l : z.I → t.I → K)
    (c : ℝ), Test t ∧ z.NZ ∧ Sends t z M r l ∧
    Ports g t.toBox z.toBox R r ∧ Ports g z.toBox t.toBox L l ∧
    p.H (Ten.choi z.toBox t.toBox M) ≤ ↑c ∧
    p.A t + p.D t - 2*(p.H.real z - c) + R.card * p.tax g ≤ target

private lemma base {s} (h : p.Claim g 0 0 s) : 0 ≤ s := by
  obtain ⟨t,z,M,r,l,c,ht,hz,sends,hr,hl,cost,low⟩ := h
  let := Fintype.ofFinite t.I
  have e : M *ᵥ t.val = z.val := by
    simpa [Matrix.mulVec,dotProduct,hr.empty,hl.empty,finsum_eq_sum_of_fintype,funext_iff]
      using (show ∀ j, _ from sends)
  have high : p.H.real z ≤ c + p.H.real t := by
    rw [← WithBot.coe_le_coe,WithBot.coe_add,p.H.coe_real ht.nz,p.H.coe_real hz]
    have := mulVec_le p.H (a := z.toBox) (b := t.toBox) M t.val
    rw [e] at this
    exact this.trans (add_le_add cost le_rfl)
  apply le_trans _ low
  simp only [Multiset.card_zero,Nat.cast_zero]
  linarith only [high,p.product ht]

private lemma add {R L s R' L' s'} (h : p.Claim g R L s) (h' : p.Claim g R' L' s') :
    p.Claim g (R+R') (L+L') (s+s') := by
  obtain ⟨t,z,M,r,l,c,ht,hz,sends,hr,hl,cost,low⟩ := h
  obtain ⟨t',z',M',r',l',c',ht',hz',sends',hr',hl',cost',low'⟩ := h'
  refine ⟨_,_,_,_,_,c+c',ht.mul ht',hz.mul hz',sends.kron sends',
    hr.kron hr',hl.kron hl',?_,?_⟩
  · rw [WithBot.coe_add]
    exact (p.H.choi_kronecker ..).trans_le (add_le_add cost cost')
  · rw [p.A_mul ht.nz ht'.nz,p.D_mul ht.nz ht'.nz,p.H.real_mul hz hz',
      Multiset.card_add,Nat.cast_add]
    exact (show _ = _ from by ring).trans_le (add_le_add low low')

private lemma translate {R L s} (h : p.Claim g R L s) (x : E) :
    p.Claim g (R.map (·+x)) (L.map (·+x)) s := by
  obtain ⟨t,z,M,r,l,c,ht,hz,sends,hr,hl,cost,low⟩ := h
  refine ⟨t.push (·+x), z.push (·+x),M,r,l,c,ht.push _,hz,sends,hr.move x,hl.move x,?_,?_⟩
  · exact ((congrArg p.H (choi_push z.toBox t.toBox M (·+x))).symm.trans
      (p.shift x _)).trans_le cost
  · rwa [p.A_move,p.D_move,p.toAnchor.move,Multiset.card_map]

private lemma pad {R L s} (h : p.Claim g R L s) (x y : E) :
    p.Claim g (x ::ₘ R) (y ::ₘ L) (s + p.tax g) := by
  obtain ⟨t,z,M,r,l,c,ht,hz,sends,hr,hl,cost,low⟩ := h
  refine ⟨t,z,M,r,l,c,ht,hz,sends,hr.pad _,hl.pad _,cost,?_⟩
  rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul, ← add_assoc]
  exact add_le_add low le_rfl

private lemma tax_eq (g : E) :
    p.tax g = (‖g‖ + p.lam/2)*Real.log 2 + 2*discount ‖g‖ p.lam +
      2*(‖g‖*Real.log 2) := by
  unfold tax fare discount
  ring

private lemma cancel (hg : g ≠ 0) {x R L s}
    (h : p.Claim g (x ::ₘ R) (x ::ₘ L) s) : p.Claim g R L s := by
  obtain ⟨t,z,M,r,l,c,ht,hz,sends,hr,hl,cost,low⟩ := h
  obtain ⟨u,a,r,hu,ha,hr',rfl⟩ := hr.peel
  obtain ⟨b,v,l,hb,hv,hl',rfl⟩ := hl.peel
  let m := midpoint ℝ x (x+g)
  have e : dist x (x+g) = ‖g‖ := (dist_comm ..).trans (dist_self_add_left ..)
  have hx : dist x m = ‖g‖/2 := by
    rw [dist_left_midpoint,e,div_eq_inv_mul]; norm_num
  have hy : dist (x+g) m = ‖g‖/2 := by
    rw [dist_right_midpoint,e,div_eq_inv_mul]; norm_num
  refine ⟨fan m t u v,z,_,_,_,c + ‖g‖*Real.log 2,test_fan ht ..,hz,
    Sends.drop m sends,hr'.pull Format.morph_fst (j := id) (fun _ _ _ h => h),
    hl'.pull (i := id) (fun _ _ _ h => h) Format.morph_fst,?_,?_⟩
  · let C := z.toBox.prod (t.toBox.prod (bit m))
    rw [WithBot.coe_add]
    apply (had p.H C (fun i => M i.1 i.2.1)
      (fun i => join K (xor (u i.2.1) (b i.1)) (xor (v i.2.1) (a i.1)) i.2.2)).trans
    refine add_le_add ((p.H.read_le (b := C) (Ten.choi z.toBox t.toBox M).val
      (fun i => (i.1,i.2.1)) (fun _ _ _ h => ⟨h.1,h.2.1⟩)).trans cost) ?_
    rw [show ‖g‖ = p.H.dist x m + p.H.dist (x+g) m by
      rw [p.real,p.real,hx,hy,add_halves]]
    exact join_le p.triv
      (fun _ _ h => congrArg₂ xor (hu h.2.1) (hb h.1))
      (fun _ _ h => congrArg₂ xor (hv h.2.1) (ha h.1))
      (fun _ _ h => h.2.2 rfl)
  · rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at low
    have hd := norm_pos_iff.mpr hg
    linarith only [low,tax_eq p g,p.A_fan hd hx.le hy.le ht hu hv,
      p.D_fan hd hx.le hy.le ht hu hv]

theorem nonneg (hg : g ≠ 0) {R L : Multiset E} (eq : R.card = L.card)
    {s} (h : p.Claim g R L s) : 0 ≤ s :=
  Postage.nonneg ⟨base p,add p,translate p,pad p,cancel p hg⟩ eq h

lemma transport (hg : g ≠ 0) {I : Type} [Finite I] {f f' : Format E I}
    {R L : Multiset E} (eq : R.card = L.card) {r l : I → I → K}
    (hr : Ports g (Box.of f) (Box.of f') R r)
    (hl : Ports g (Box.of f') (Box.of f) L l)
    (same : ∀ i, r i i * l i i = 1)
    (diff : ∀ i j, i ≠ j → r i j * l j i = 0)
    {x} (ht : Test (Ten.of f x)) :
    2 * p.H.real (Ten.of f' x) ≤
      p.H.real (Ten.of f x) + p.A (Ten.of f x) + R.card * p.tax g := by
  let M : Matrix I I K := Matrix.of fun _ _ => 1
  have sends : Sends (Ten.of f x) (Ten.of f' x) M r l := by
    intro j; change I at j
    change (∑ᶠ i, 1 * r i j * l j i * x i) = x j
    simp only [one_mul]
    rw [finsum_eq_single _ j, same, one_mul]
    exact fun i e => by rw [diff i j e,zero_mul]
  have := p.nonneg hg eq ⟨_,Ten.of f' x,_,_,_,0,ht,ht.nz,sends,hr,hl,
    p.triv.sep_nonpos (Format.Sep.const _),le_rfl⟩
  linarith only [this,p.D_le ht]

end Docket

open Classical in
def testK (K : Type) [One K] [Zero K] (P : Prop) : K := if P then 1 else 0

def Stamp (K : Type) [Field K] (g : E) (b c : Box E) (fee : ℝ)
    (P : b.I → c.I → Prop) : Prop :=
  ∃ s : Multiset E, s.card * Real.log 2 ≤ fee ∧
    Ports g b c s (fun i j => testK K (P i j))

namespace Stamp
variable {r r' : ℝ} {P Q : b.I → c.I → Prop}

lemma mono (h : Stamp K g b c r P) (le : r ≤ r') : Stamp K g b c r' P :=
  let ⟨s,l,w⟩ := h; ⟨s,l.trans le,w⟩

lemma cong (h : Stamp K g b c r P) (e : ∀ i j, P i j ↔ Q i j) : Stamp K g b c r Q :=
  (funext fun i => funext fun j => propext (e i j)) ▸ h

lemma triv : Stamp K g b c 0 (fun _ _ => True) :=
  ⟨0,by simp,by simp [testK]; exact Ports.nil⟩

lemma pair (h : Stamp K g b c r P) (h' : Stamp K g b c r' Q) :
    Stamp K g b c (r+r') (fun i j => P i j ∧ Q i j) := by
  obtain ⟨s,hs,w⟩ := h; obtain ⟨t,ht,v⟩ := h'
  refine ⟨s+t,by rw [Multiset.card_add,Nat.cast_add,add_mul]; exact add_le_add hs ht,?_⟩
  convert w.add v using 1
  funext i j
  unfold testK; split_ifs <;> simp_all only [and_self,one_mul,zero_mul,mul_zero] <;> tauto

variable {I : Type}

lemma all (s : Finset I) {r : I → ℝ} {p : I → b.I → c.I → Prop}
    (h : ∀ i, Stamp K g b c (r i) (p i)) :
    Stamp K g b c (∑ a ∈ s, r a) (fun i j => ∀ a ∈ s, p a i j) := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact triv
  | insert a _ ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a).pair ih).cong (by simp)

variable (K) in
lemma one {x} {u : b.I → Bool} {v : c.I → Bool}
    (hu : b.fmt.Local x u) (hv : c.fmt.Local (x+g) v) :
    Stamp K g b c (Real.log 2) (fun i j => u i = v j) := by
  refine ⟨x ::ₘ 0,by simp,?_⟩
  convert Ports.cons (K := K) hu hv .nil using 1
  funext i j
  by_cases e : u i = v j <;> simp [edge,testK,e]

variable (K) in
lemma send [Finite I] [Nonempty I] {x} {u : b.I → I} {v : c.I → I}
    (hu : b.fmt.Local x u) (hv : c.fmt.Local (x+g) v) :
    Stamp K g b c (Real.log (Nat.card I) + Real.log 2) (fun i j => u i = v j) := by
  let n := ⌈Real.log (Nat.card I) / Real.log 2⌉₊
  let := Fintype.ofFinite I
  have le : Nat.card I ≤ 2^n := by
    rw [← Nat.cast_le (α := ℝ),Nat.cast_pow,Nat.cast_ofNat,
      ← Real.log_le_log_iff (Nat.cast_pos.mpr Nat.card_pos) (by positivity),Real.log_pow]
    exact (div_le_iff₀ log_two_pos).mp (Nat.le_ceil _)
  obtain ⟨e⟩ : Nonempty (I ↪ (Fin n → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using le)
  have := all Finset.univ (fun k => one K (u := fun i => e (u i) k) (v := fun j => e (v j) k)
    (b := b) (c := c) (x := x) (g := g)
    (fun _ _ h => congrFun (congrArg e (hu h)) _) (fun _ _ h => congrFun (congrArg e (hv h)) _))
  refine (this.cong (Q := fun i j => u i = v j) (by simp [← funext_iff])).mono ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg (log_card_nonneg I) log_two_pos.le)).le log_two_pos.le).trans_eq
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne',one_mul]

end Stamp

lemma fare_nonneg {d} (hd : 0 < d) (lam) : 0 ≤ fare d lam := by
  unfold fare
  field_simp
  nlinarith only [sq_nonneg (lam-d/2),sq_nonneg d]

lemma Ports.lengthen {s w} (h : Ports (K := K) g b c s w) {n} (hn : s.card ≤ n) :
    ∃ t, Ports g b c t w ∧ t.card = n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_,h,rfl⟩
  | succ _ _ ih =>
    obtain ⟨_,h,e⟩ := ih
    exact ⟨_,h.pad 0,by rw [Multiset.card_cons,e]⟩

namespace Docket
variable [NormedSpace ℝ E] [NumberField K] [Places K] (p : Docket E K)

lemma ship (hg : g ≠ 0) {I : Type} [Finite I] {f f' : Format E I}
    {cost : ℝ} {r l : I → I → Prop}
    (hr : Stamp K g (Box.of f) (Box.of f') cost r)
    (hl : Stamp K g (Box.of f') (Box.of f) cost l)
    (e : ∀ i j, r i j ∧ l j i ↔ i = j)
    {x} (ht : Test (Ten.of f x)) :
    2 * p.H.real (Ten.of f' x) ≤
      p.H.real (Ten.of f x) + p.A (Ten.of f x) + fare ‖g‖ p.lam * cost := by
  obtain ⟨R,rle,rp⟩ := hr
  obtain ⟨L,lle,lp⟩ := hl
  obtain ⟨_,rp',rlen⟩ := rp.lengthen (le_max_left _ L.card)
  obtain ⟨_,lp',llen⟩ := lp.lengthen (le_max_right R.card _)
  refine (p.transport hg (rlen.trans llen.symm) rp' lp' ?_ ?_ ht).trans
    (add_le_add le_rfl ?_)
  · intro i
    obtain ⟨a,b⟩ := (e i i).mpr rfl
    simp [testK,a,b]
  · intro i j h
    have := mt (e i j).mp h
    unfold testK; split_ifs <;> first | (exfalso; exact this ⟨by assumption,by assumption⟩) | simp
  rw [rlen,tax,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (fare_nonneg (norm_pos_iff.mpr hg) _)
  rcases le_total R.card L.card with l|l
  · rwa [max_eq_right l]
  rwa [max_eq_left l]

lemma bulk (hg : g ≠ 0) (h : E) {R : Type} [Finite R] [Nonempty R] [Nonempty b.I]
    (size : Nat.card R ≤ Nat.card b.I)
    (n : ℕ) (x : (Fin n → R × b.I) → K) :
    let t := (((Box.leg h R).prod b)^n).tensor x
    let z := (((Box.leg (h+(g+g)) R).prod b)^n).tensor x
    Test t →
    2 * p.H.real z ≤ p.H.real t + p.A t +
      fare ‖g‖ p.lam * (n * Real.log (Nat.card b.I) + (b.support.card+1)*Real.log 2) := by
  intro t z ht
  let I := Fin n → R × b.I
  let hub (i : I) k := (i k).1
  let leg q (i : I) k := b.coord q (i k).2
  let f : Format E I := t.fmt
  let f' : Format E I := z.fmt.map (· + -g)
  let cost := n * Real.log (Nat.card b.I) + (b.support.card+1)*Real.log 2
  have hr : Stamp K g (Box.of f) (Box.of f') cost (fun i j => hub i = hub j) := by
    have u : f.Local h hub := fun _ _ e => funext fun k => (e k).1 rfl
    have v : f'.Local (h+g) hub := fun _ _ e => funext fun k =>
      ((Format.map_agrees.mp e) _ (show h + (g+g) + -g = h+g by abel) k).1 rfl
    refine (Stamp.send K u v).mono ?_
    rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log
      (Nat.cast_pos.mpr Nat.card_pos) (by exact_mod_cast size)) (by positivity))
      (le_mul_of_one_le_left log_two_pos.le (by simp))
  have left q : Stamp K g (Box.of f') (Box.of f)
      (n * b.rate q + Real.log 2) (fun i j => leg q i = leg q j) := by
    have u : f'.Local (q+ -g) (leg q) := fun _ _ e => funext fun k =>
      b.fmt.coord_local q ((Format.map_agrees.mp e) _ rfl k).2
    have v : f.Local ((q+ -g) + g) (leg q) := by
      rw [show q+ -g+g = q by abel]
      exact fun _ _ e => funext fun k => b.fmt.coord_local q (e k).2
    have : Nonempty (b.alphabet q) := ⟨b.coord q Classical.ofNonempty⟩
    refine (Stamp.send K u v).mono ?_
    rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]; exact le_rfl
  rw [← p.toAnchor.move (-g) z]
  refine p.ship hg hr ((Stamp.all b.support left).mono ?_) ?_ ht
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_rate b.on_support,
      Finset.sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) log_two_pos.le)
  intro i j
  exact ⟨fun ⟨a,e⟩ => funext fun k => Prod.ext (congrFun a k)
    (Format.On.inject b.on_support (funext fun q => congrFun (e q q.2).symm k)),
    by rintro rfl; simp⟩

end Docket

/-- The two kinds of comparison targets. -/
inductive Motion (lam : ℝ) :
    {I : Type} → Format E I → Format E I → ℝ → Prop where
  | stay {I} (f : Format E I) : Motion lam f f 0
  | hub (h g : E) (hg : g ≠ 0) (b : Box E) (R : Type) [Finite R]
      (size : Nat.card R ≤ Nat.card b.I) :
      Motion lam ((Format.leg h R).prod b.fmt)
        ((Format.leg (h+(g+g)) R).prod b.fmt) (fare ‖g‖ lam * Real.log (Nat.card b.I))

omit [NormedAddCommGroup E] in
lemma nz_smul {a : K} {t : Ten E K} (ha : a ≠ 0) (ht : t.NZ) : (a • t).NZ :=
  smul_ne_zero ha ht

omit [NormedAddCommGroup E] in
lemma map_bulk {L : Type} [Field L] (σ : K →+* L) (a : K) (t : Ten E K) (n : ℕ) :
    (a • t^n).mapCoeff σ = σ a • (t.mapCoeff σ)^n := by
  refine congrArg (t.toBox^n).tensor (show _ = (σ a • (t.mapCoeff σ)^n).val from ?_)
  funext i
  change σ (a * ∏ᶠ k : Fin n, t.val (i k)) = σ a * ∏ᶠ k : Fin n, σ (t.val (i k))
  simp [finprod_eq_prod_of_fintype]

variable [NumberField K] [Places K]

/-- Power denominator-clearing budget. -/
def Clears (t : Ten E K) (B : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∃ a : K, a ≠ 0 ∧ Test (a • t^n) ∧
    ∀ σ : K →+* ℂ, Real.log ‖σ a‖ ≤ n*B+C

omit [NormedAddCommGroup E] in
lemma clears_zero {t : Ten E K} (h : Test t) : Clears t 0 :=
  ⟨0,fun n => ⟨1,one_ne_zero,by
    rw [show (1 : K) • (t^n) = t^n from congrArg (t^n).toBox.tensor (one_smul K (t^n).val)]
    exact h.pow n,by simp⟩⟩

namespace Docket
variable [NormedSpace ℝ E] (p : Docket E K)

private lemma H_bulk {t : Ten E K} {a : K} (ht : t.NZ) (n : ℕ) (ha : a ≠ 0) :
    p.H.real (a • t^n) = n * p.H.real t := by
  have hn : (t^n).NZ := by simp [ht]
  rw [← p.H.real_pow,← WithBot.coe_eq_coe,p.H.coe_real hn,
    p.H.coe_real (nz_smul ha hn),p.H.apply_smul,p.triv,LogVal.trivial_of_ne ha,zero_add]

private lemma A_bulk {t : Ten E K} {a : K} (ht : t.NZ) (n : ℕ)
    (ha : a ≠ 0) {b} (hb : ∀ σ : K →+* ℂ, Real.log ‖σ a‖ ≤ b) :
    p.A (a • t^n) ≤ p.lam*b + n*p.A t := by
  unfold A
  rw [← p.state.smul, ← p.state.const (p.lam*b), ← p.state.add]
  refine p.state.mono fun x => ?_
  simp only [archEval,infEval,ContinuousMap.coe_mk,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.const_apply,smul_eq_mul]
  rw [Finset.mul_expect, ← Finset.expect_const
    (Finset.univ_nonempty (α := K →+* ℂ)) (p.lam*b), ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect (fun σ _ => ?_)
  have h₁ : ((t.mapCoeff σ)^n).NZ := by simp [ht]
  have h₂ : σ a ≠ 0 := by simpa
  rw [map_bulk, ← Price.real_pow, ← WithBot.coe_le_coe, WithBot.coe_add,
    Price.coe_real _ h₁, Price.coe_real _ (nz_smul h₂ h₁),
    Price.apply_smul,fee_of_pos _ (norm_pos_iff.mpr h₂)]
  exact add_le_add (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (hb σ) p.pos.le)) le_rfl

variable {I : Type} [Finite I] {f f' : Format E I} {cost : ℝ}

private lemma motion_bulk (m : Motion p.lam f f' cost) {x : I → K} (hx : x ≠ 0) :
    ∃ C : ℝ, ∀ (n : ℕ) (a : K),
      let t := a • (Ten.of f x)^n
      let z := a • (Ten.of f' x)^n
      Test t → 2*p.H.real z ≤ p.H.real t + p.A t + (n*cost + C) := by
  cases m with
  | stay =>
    refine ⟨0,fun n a => ?_⟩
    intro t z ht
    change 2*p.H.real t ≤ _
    linarith only [p.product ht,p.D_le ht]
  | hub h g hg b R size =>
    obtain ⟨⟨i,j⟩,-⟩ := Function.ne_iff.mp hx
    have : Nonempty R := ⟨i⟩; have : Nonempty b.I := ⟨j⟩
    refine ⟨fare ‖g‖ p.lam * ((b.support.card+1)*Real.log 2),fun n a => ?_⟩
    intro t z ht
    rw [mul_left_comm (n : ℝ), ← mul_add]
    exact p.bulk hg h size n t.val ht

theorem motion (m : Motion p.lam f f' cost) {x : I → K} {B}
    (hx : x ≠ 0) (cl : Clears (Ten.of f x) B) :
    2*p.H.real (Ten.of f' x) ≤
      p.H.real (Ten.of f x) + p.A (Ten.of f x) + cost + p.lam*B := by
  obtain ⟨C,u⟩ := p.motion_bulk m hx
  obtain ⟨D,v⟩ := cl
  by_contra! low
  obtain ⟨n,hn⟩ := exists_nat_gt ((C+p.lam*D) /
    (2*p.H.real (Ten.of f' x) -
      (p.H.real (Ten.of f x) + p.A (Ten.of f x) + cost + p.lam*B)))
  obtain ⟨a,ha,ht,hb⟩ := v n
  have l := u n a ht
  have t : (Ten.of f x).NZ := hx
  rw [p.H_bulk (show (Ten.of f' x).NZ from hx) n ha,p.H_bulk t n ha] at l
  linarith only [l,p.A_bulk t n ha hb,(div_lt_iff₀ (sub_pos.mpr low)).mp hn]

end Docket
end BSD.Ad.Build

end OAI.NumberTheory.BirchSwinnertonDyer
