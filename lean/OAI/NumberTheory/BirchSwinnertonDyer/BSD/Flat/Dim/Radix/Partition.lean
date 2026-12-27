module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix.Switch

/-!
# Striping by cyclic scatter

A mixer redistributes records by rows with count guarantee per key.
The mixer on a product of row-index types is obtained by composing
the mixers along the two axes. The base case sorts then distributes
cyclically.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix
noncomputable section

variable {A C I J M N : Type} [View A] [Fintype I] [Fintype J] [Fintype M] [Fintype N]

/-- Depth k, overload E. -/
def Mixes (r : Rate) (I M : Type) [Fintype I] [Fintype M]
    (a : A → C) (k E : ℕ) : Prop :=
  ∃ f : (I × M → A) → (I × M → A),
    Route r (Fintype.card I * Fintype.card M * k) f ∧
    ∀ x i c, Fintype.card I * tally (fun j ↦ a (f x (i,j)) = c) ≤
      tally (fun p ↦ a (x p) = c) + Fintype.card I * E

namespace Mixes
variable {r : Rate} {a : A → C} {k l E F : ℕ}

lemma error (h : Mixes r I M a k E) (le : E ≤ F) : Mixes r I M a k F := by
  obtain ⟨f,h,t⟩ := h
  exact ⟨f,h,fun _ _ _ ↦ (t _ _ _).trans (by gcongr)⟩

variable [Fintype A]

lemma reindex (h : Mixes r I M a k E) (e : J ≃ I) (d : N ≃ M) :
    Mixes r J N a k E := by
  obtain ⟨f,h,t⟩ := h
  unfold Mixes
  rw [Fintype.card_congr e,Fintype.card_congr d]
  let u := e.prodCongr d
  refine ⟨_, (h.pre u.symm).post u, fun x i c ↦ ?_⟩
  let y := fun p ↦ x (u.symm p)
  have T := t y (e i) c
  rw [tally_equiv d (fun j ↦ a (f y (u (i,j))) = c) (fun j ↦ a (f y (e i,j)) = c) (fun _ ↦ Iff.rfl)]
  rwa [tally_equiv u.symm (fun p ↦ a (y p) = c) (fun p ↦ a (x p) = c) (fun _ ↦ Iff.rfl)] at T

/-- Wider rows by repeating. -/
lemma repeat_cols (N : Type) [Fintype N] (h : Mixes r I M a k E) :
    Mixes r I (N × M) a k (Fintype.card N * E) := by
  obtain ⟨f,h,t⟩ := h
  let u : N × I × M ≃ I × N × M :=
    ⟨fun x ↦ (x.2.1,x.1,x.2.2), fun x ↦ (x.2.1,x.1,x.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨_, (((h.pow N).pre u).post u.symm).mono (le_of_eq ?_), fun x i c ↦ ?_⟩
  · rw [Fintype.card_prod]; ring
  · let y (n : N) (p : I × M) := x (u (n,p))
    rw [tally_prod, Finset.mul_sum,
      ← tally_equiv u (fun p ↦ a (y p.1 p.2) = c) (fun p ↦ a (x p) = c) (fun _ ↦ Iff.rfl),
      tally_prod, mul_left_comm (Fintype.card I)]
    simpa [Finset.sum_add_distrib,u,y] using Finset.sum_le_sum (s := Finset.univ)
      (fun n _ ↦ t (y n) i c)

/-- Product rows: the first mixing acts along first axis, guaranteeing
balance across row strips with fixed first coordinate. The second acts
within each strip. -/
lemma prod_rows (h : Mixes r I M a k E) (z : Mixes r J M a l F) :
    Mixes r (I × J) M a (k+l) (E+F) := by
  obtain ⟨f,h,t⟩ := h
  obtain ⟨g,z,s⟩ := z
  let u : J × I × M ≃ (I × J) × M :=
    ⟨fun x ↦ ((x.2.1,x.1),x.2.2), fun x ↦ (x.1.2,x.1.1,x.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let v : (I × J) × M ≃ I × J × M := Equiv.prodAssoc ..
  have run := (((h.pow J).pre u).post (u.trans v).symm).trans ((z.pow I).post v)
  unfold Mixes
  rw [Fintype.card_prod]
  refine ⟨_, run.mono (le_of_eq (by ring)), ?_⟩
  rintro x ⟨i,j⟩ c
  let y j p := x (u (j,p))
  let strip (p : J × M) := f (y p.1) (i,p.2)
  have strip_bound :
      Fintype.card I * tally (fun p ↦ a (strip p) = c) ≤
      tally (fun p ↦ a (x p) = c) + Fintype.card J*(Fintype.card I * E) := by
    rw [← tally_equiv u (fun p ↦ a (y p.1 p.2) = c) (fun p ↦ a (x p) = c) (fun _ ↦ Iff.rfl),
      tally_prod, Finset.mul_sum]
    rw [tally_prod (I := J) (J := I × M)]
    simpa [strip,Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ ↦ t (y j) i c)
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (s strip j c)).trans ?_
  rw [mul_add]
  exact (Nat.add_le_add_right strip_bound _).trans (le_of_eq (by ring))

lemma pow_rows {d : ℕ} (h : Mixes r (Fin d) M a 1 E) (k : ℕ) :
    Mixes r (Fin (d^(k+1))) M a (k+1) ((k+1)*E) := by
  induction k with
  | zero => rw [zero_add,pow_one,one_mul]; exact h
  | succ k ih =>
    rw [pow_succ,add_mul (k+1) 1,one_mul]
    exact (ih.prod_rows h).reindex finProdFinEquiv.symm (.refl M)

variable {D : ℕ} {a : A → Fin D}

lemma cyclic (h : Ready r) (box : Box r.p A)
    (wa : Runs (128*r.p) a) (l : D ≤ 2^r.p)
    {d m : ℕ} (e : m*d = 2^r.g) :
    Mixes r (Fin d) (Fin m) a 1 1 := by
  let u := (Equiv.prodComm _ _).trans (grid e)
  have run := ((switch h box wa l).pre u.symm).post u
  refine ⟨_, run.mono (le_of_eq (by simp [← e,mul_comm])), fun x i c ↦ ?_⟩
  let y := fun j ↦ x (u.symm j)
  have s : Shuffle x (arranged a y) :=
    (Shuffle.relabel x u.symm).trans (shuffle_arranged a y)
  rw [← s.count (fun x ↦ a x = c), mul_one, Fintype.card_fin]
  exact scatter e (monotone_arranged a y) c i

/-- Row length m, chunk size t (to be unpacked later). -/
lemma stripes (h : Ready r) (box : Box r.p A)
    (wa : Runs (128*r.p) a) (l : D ≤ 2^r.p)
    {d m t : ℕ} (e : m*t = 2^r.g) (ed : d ∣ 2^r.g) (td : t ∣ d) (k : ℕ) :
    Mixes r (Fin (d^(k+1))) (Fin m) a (k+1) ((k+1)*d) := by
  obtain ⟨b,eb⟩ := ed
  obtain ⟨s,es⟩ := td
  have tp : 0 < t := by
    by_contra! z
    rw [show t = 0 by omega,mul_zero] at e
    exact (Nat.two_pow_pos r.g).ne e
  apply pow_rows
  have stage := (cyclic h box wa l ((mul_comm b d).trans eb.symm)).repeat_cols (Fin s)
  have me : m = s*b := Nat.eq_of_mul_eq_mul_left tp
    (by rw [mul_comm t m, e, eb, es, mul_assoc])
  rw [me]
  exact (stage.reindex (.refl _) finProdFinEquiv.symm).error
    (by simpa [es] using Nat.mul_le_mul_right s tp)

end Mixes

variable {d m t n : ℕ} [NeZero t] {col : A → Fin d}

omit [View A] in
/-- Chunk key. Reserve last key for mixed chunks. -/
def shade (col : A → Fin d) (z : Fin t → A) : Fin (d+1) :=
  if decide ((fun i ↦ col (z i)) = fun _ ↦ col (z 0))
    then (col (z 0)).castSucc else Fin.last _

section
omit [View A]

lemma shade_one (z : Fin t → A) (c : Fin d)
    (h : shade col z = c.castSucc) (i : Fin t) :
    col (z i) = c := by
  simp only [shade,decide_eq_true_eq] at h
  split at h
  · rename_i e
    exact (congrFun e i).trans (Fin.castSucc_injective _ h)
  · exact False.elim (Fin.castSucc_ne_last c h.symm)

lemma shade_two (z : Fin t → A) (i : Fin t) :
    shade col z = Fin.last d ∨ shade col z = (col (z i)).castSucc := by
  simp only [shade,decide_eq_true_eq]
  split
  · rename_i h
    exact .inr (by rw [show col (z i) = col (z 0) from congrFun h i])
  · exact .inl rfl

lemma shade_lo (z : I → Fin t → A) (c : Fin d) :
    tally (fun i ↦ shade col (z i) = c.castSucc) * t ≤
    tally (fun p : I × Fin t ↦ col (z p.1 p.2) = c) := by
  rw [tally_prod,tally_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split
  · rename_i h
    rw [tally_true _ (shade_one _ _ h), Fintype.card_fin, one_mul]
  · simp

lemma shade_hi (z : I → Fin t → A) (c : Fin d) :
    tally (fun p : I × Fin t ↦ col (z p.1 p.2) = c) ≤
    (tally (fun i ↦ shade col (z i) = c.castSucc) +
     tally (fun i ↦ shade col (z i) = Fin.last _)) * t := by
  rw [tally_prod, tally_sum (I := I), tally_sum (I := I),
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h : ∃ j, col (z i j) = c
  · obtain ⟨j,h⟩ := h
    refine (tally_le_card _).trans ?_
    rw [Fintype.card_fin,add_mul]
    rcases shade_two (col := col) (z i) j with l | l
    · rw [_root_.ite_eq_left l, one_mul]
      omega
    · rw [h] at l
      rw [_root_.ite_eq_left l, one_mul]
      omega
  · rw [tally_false _ (fun j e ↦ h ⟨j,e⟩)]
    exact Nat.zero_le _

/-- Few mixed chunks per sorted row. -/
lemma shade_mixed (x : Fin n → A) (h : Monotone (fun i ↦ col (x i)))
    (e : m*t = n) :
    tally (fun i ↦ shade col (fun j ↦ x (grid e (i,j))) = Fin.last _) ≤ d := by
  let Mixed (i) := shade col (fun j ↦ x (grid e (i,j))) = Fin.last _
  rw [tally_card Mixed]
  let key (i : {i // Mixed i}) := col (x (grid e (i,0)))
  have strict : StrictMono key := by
    rintro ⟨i,hi⟩ ⟨j,_⟩ (l : i < j)
    by_contra! le
    change col (x (grid e (j,0))) ≤ col (x (grid e (i,0))) at le
    have same : (fun a ↦ col (x (grid e (i,a)))) =
        fun _ ↦ col (x (grid e (i,0))) :=
      funext fun a ↦ le_antisymm ((h (grid_row e l a 0).le).trans le)
        (h (grid_col e i (Fin.zero_le _)))
    simp only [Mixed,shade,decide_eq_true_eq,_root_.ite_eq_left same] at hi
    exact Fin.castSucc_ne_last _ hi
  simpa using Fintype.card_le_of_injective key strict.injective

/-- Extract record balance from chunk balance. -/
lemma shade_transfer (y : I → Fin t → A) (z : J → Fin t → A) {q E : ℕ}
    (mix : tally (fun i ↦ shade col (y i) = Fin.last _) ≤ q*d)
    (bal : ∀ c, q * tally (fun j ↦ shade col (z j) = c) ≤
      tally (fun i ↦ shade col (y i) = c) + q*E)
    (c : Fin d) :
    q * tally (fun p : J × Fin t ↦ col (z p.1 p.2) = c) ≤
      tally (fun p : I × Fin t ↦ col (y p.1 p.2) = c) + q * (t*(d+2*E)) := by
  refine (Nat.mul_le_mul_left _ (shade_hi (col := col) z c)).trans ?_
  rw [← mul_assoc,mul_add]
  have b := Nat.add_le_add (bal c.castSucc)
    ((bal (Fin.last _)).trans (Nat.add_le_add_right mix _))
  refine (Nat.mul_le_mul_right _ b).trans ?_
  refine le_trans ?_ (Nat.add_le_add_right (shade_lo (col := col) y c) _)
  exact le_of_eq (by ring)

end

lemma runs_shade (w : Wired col) {v p : ℕ} (l : d+1 ≤ 2^v) (lp : t*v ≤ p) :
    Runs (128*p) (shade (t := t) col) := by
  let x (z : Fin t → A) := fun i ↦ col (z i)
  let y (z : Fin t → A) := fun _ : Fin t ↦ col (z 0)
  let s z := decide (x z = y z)
  have th : Thin p (Fin t → Fin d) :=
    (Thin.pi fun _ ↦ Thin.fin (by omega : d ≤ 2^v)).mono (by simpa)
  have e : Runs (0+2*p) s :=
    (Reads.wired _ ((show Wired x from .pi fun i ↦ w.comp (Wired.id.app i)).pair
      (show Wired y from .pi fun _ ↦ w.comp (Wired.id.app 0)))).trans
      (Honors.eq (th.fits _)).reads
  have hi : Wired (fun z : Fin t → A ↦ (col (z 0)).castSucc) :=
    .of_finVal (show Wired (fun z : Fin t → A ↦ (col (z 0)).val) from
      Wired.finVal.comp (w.comp (Wired.id.app _)))
  have vp : v ≤ p := by
    simpa using (Nat.mul_le_mul_right v (show 1 ≤ t from NeZero.pos t)).trans lp
  exact ((Reads.pair e (Reads.wired _ (hi.pair (Wired.const (Fin.last d))))).trans
    (Honors.ite s ((Thin.fin l).fits _)).reads).mono (by omega)

variable {r : Rate} [Fintype A]

lemma Mixes.lift (h : Ready r) (box : Box r.p A)
    (w : Wired col) (l : d ≤ 2^r.p)
    (e : m*t = 2^r.g) {k E : ℕ} (lk : k ≤ 4*t)
    (mix : Mixes r I (Fin m) (shade (t := t) col) k E) :
    Mixes r I (Word r.g) col 5 (t*(d+2*E)) := by
  obtain ⟨g,hg,b⟩ := mix
  let u : (I × Fin m) × Fin t ≃ I × Word r.g :=
    (Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (grid e))
  have sort := ((switch_wired h box w l).pow I).post u
  refine ⟨_, ((sort.trans hg.unpack).post u.symm).mono ?_, fun x i c ↦ ?_⟩
  · simp only [Word,Fintype.card_fin]
    rw [← e]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ lk) _).trans (le_of_eq (by ring))
  let row i := arranged col (fun j ↦ x (i,j))
  let y (p : I × Fin m) a := row p.1 (grid e (p.2,a))
  have mix : tally (fun p ↦ shade col (y p) = Fin.last _) ≤ Fintype.card I * d := by
    rw [tally_prod]
    simpa [y] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
      shade_mixed (row i) (monotone_arranged col _) e)
  let z j := g y (i,j)
  have sh : Shuffle x (Function.uncurry y) := sort.shuffle x
  rw [← sh.count (fun a ↦ col a = c)]
  change _ * tally (fun j ↦ col (Function.uncurry z ((grid e).symm j)) = c) ≤ _
  rw [tally_equiv (grid e).symm _ (fun p ↦ col (Function.uncurry z p) = c) (fun _ ↦ Iff.rfl)]
  exact shade_transfer y z mix (b y i) c

variable {b w : ℕ}

omit [NeZero t] in
lemma Scale.mix (s : Scale r t b w) (box : Box w A) {c : A → Word b}
    (wa : Wired c) (k : ℕ) (lk : k+1 ≤ 4*t) :
    Mixes r (Fin ((2^b)^(k+1))) (Word r.g) c 5
      (t*(1+8*t) * 2^b) := by
  let : NeZero t := ⟨Nat.ne_zero_of_lt s.tpos⟩
  have ed : 2^b ∣ 2^r.g := pow_dvd_pow _ (by rw [s.span]; omega)
  obtain ⟨m,em⟩ := s.dvd.trans ed
  have e : m*t = 2^r.g := (mul_comm ..).trans em.symm
  have l : 2^b + 1 ≤ 2^w := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) s.color
    rw [pow_succ] at h
    have := Nat.two_pow_pos b
    omega
  have l' := l.trans (Nat.pow_le_pow_right (by decide) s.wle)
  refine (Mixes.lift s.toReady (box.mono s.wle) wa (by omega) e lk
    (Mixes.stripes s.toReady ((box.fun_type (Fin t)).mono (by simpa using s.chunk))
      (runs_shade wa l s.chunk) l' e ed s.dvd k)).error ?_
  calc
    _ ≤ t * (2^b + 2*(4*t * 2^b)) := by gcongr
    _ = _ := by ring

end

/-!
# Correcting the boundaries

Row outputs are sorted with almost the right population per color.
Thus an element near a color boundary can only have one of the two
adjacent colors; conversely outside a boundary the corresponding cut
already classifies correctly. Correct all boundaries in parallel.
-/
noncomputable section

variable {A I : Type} [View A] [Fintype A] [Fintype I] {r : Rate}

section
variable {J : Type} [Fintype J] [DecidableEq J] (z : I → J)

lemma Route.fibers
    {f : ∀ j, ({i // z i = j} → A) → ({i // z i = j} → A)}
    (h : ∀ j, Route r (Fintype.card {i // z i = j}) (f j)) :
    ∃ g : (I → A) → (I → A), Route r (Fintype.card I) g ∧
      ∀ x j i, g x i.val = f j (fun i ↦ x i.val) i := by
  let e := Equiv.sigmaFiberEquiv z
  refine ⟨_, (((Route.sigma h).pre e).post e.symm).mono ?_, fun x j i ↦ ?_⟩
  · rw [← Fintype.card_sigma,Fintype.card_congr e]
  · have : e.symm i.val = ⟨j,i⟩ := e.symm_apply_apply ⟨j,i⟩
    exact congrArg (fun p : Sigma _ ↦ f p.1 (fun i ↦ x i.val) p.2) this

end

private lemma sum_loc {p q : I → ℕ} (h : (∑ i, p i) = ∑ i, q i)
    (s : I → Prop) [DecidablePred s] (k : ∀ i, ¬ s i → p i = q i) :
    (∑ i : {i // s i}, p i) = ∑ i : {i // s i}, q i := by
  rw [← Fintype.sum_subtype_add_sum_subtype s p,
    ← Fintype.sum_subtype_add_sum_subtype s q] at h
  have : (∑ i : {i // ¬ s i}, p i) = ∑ i : {i // ¬ s i}, q i :=
    Finset.sum_congr rfl fun i _ ↦ k _ i.property
  rw [this] at h
  exact Nat.add_right_cancel h

variable {d : ℕ}

def Near (z : Fin (d+1)) (c : Fin d) := c.val ≤ z.val ∧ z.val ≤ c.val+1

lemma Near.eq {z : Fin (d+1)} {a b : Fin d} (ha : Near z a) (hb : Near z b)
    (h : a.val < z.val ↔ b.val < z.val) : a = b := by
  unfold Near at *; omega

lemma Near.off {u z : Fin (d+1)} {a b : Fin d} (ha : Near u a) (hb : Near u b)
    (ne : u ≠ z) : a.val < z.val ↔ b.val < z.val := by
  unfold Near at *; omega

lemma correct (h : Priced r) (box : Box r.p A) {col : A → Fin d}
    (w : Wired col) (l : d+1 ≤ 2^r.p) (size : Fintype.card I ≤ 2^r.p)
    (z : I → Fin (d+1)) (t : I → Fin d) (ht : ∀ i, Near (z i) (t i)) :
    ∃ g : (I → A) → (I → A), Route r (Fintype.card I) g ∧
      ∀ x, Shuffle (fun i ↦ col (x i)) t → (∀ i, Near (z i) (col (x i))) →
        ∀ i, col (g x i) = t i := by
  let bit (c : Fin (d+1)) (a : Fin d) := decide (a.val < c.val)
  have wb (c) : Runs (128*r.p) (fun x ↦ bit c (col x)) :=
    ((Reads.wired _ ((Wired.finVal.comp w).pair (Wired.const c.val))).trans
      (Honors.nat_lt (b := r.p)
        (fun x ↦ (col x).isLt.trans_le (by omega))
        (fun _ ↦ c.isLt.trans_le l)).reads).mono (by have := h.pos; omega)
  choose f cost spec using fun c ↦ binary h box (wb c)
    (fun i : {i // z i = c} ↦ bit c (t i.val))
    ((Fintype.card_subtype_le _).trans size)
  obtain ⟨g,route,eq⟩ := Route.fibers z cost
  refine ⟨g,route,fun x s near ↦ ?_⟩
  suffices aux : ∀ c (i : {i // z i = c}), col (g x i.val) = t i.val by
    exact fun i ↦ aux _ ⟨i,rfl⟩
  intro c i
  rw [eq x c i]
  refine Near.eq (z := c) ?_ (by simpa only [i.property] using ht i.val) ?_
  · exact ((cost c).shuffle (fun j ↦ x j.val)).all (p := fun a ↦ Near c (col a))
      (fun j ↦ by simpa only [j.property] using near j.val) i
  · have q := spec c (fun i ↦ x i.val) (sum_loc
      (s.symm.sum fun a ↦ (bit c a).toNat) (fun i ↦ z i = c)
      (fun i ne ↦ by simp [bit,(near i).off (ht i) ne])) i
    simpa [bit] using q

variable {n s E : ℕ}

/-- Fixed zones good for *every* nearly balanced sorted row. -/
lemma zones (e : d*s = n) (sp : 0 < s) (margin : 2*(d*E) ≤ s) :
    ∃ z : Fin n → Fin (d+1), ∀ f : Fin n → Fin d, Monotone f →
      (∀ c, tally (fun j ↦ f j = c) ≤ s+E) →
      ∀ i, Near (z i) (f i) := by
  refine ⟨fun i ↦ ⟨(i.val+d*E)/s, (Nat.div_lt_iff_lt_mul sp).mpr
    (by rw [add_mul,e,one_mul]; omega)⟩, fun f h cnt i ↦ ?_⟩
  let c := f i
  have hi (P) : tally (fun j ↦ P (f j)) ≤ tally P * s + d*E := by
    refine (tally_le_keys cnt P).trans ?_
    rw [mul_add]
    have : tally P ≤ d := by simpa using tally_le_card P
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  have lo (P) : tally P * s ≤ tally (fun j ↦ P (f j)) + d*E := by
    have eq := congrArg (· * s) (tally_not P)
    simp only [Fintype.card_fin,add_mul,e] at eq
    have q := tally_not (fun j ↦ P (f j))
    rw [Fintype.card_fin] at q
    have := hi (fun x ↦ ¬ P x)
    simp only at this; omega
  change c.val ≤ (i.val+d*E)/s ∧ (i.val+d*E)/s ≤ c.val+1
  constructor
  · have b := lo (· < c)
    have z : tally (· < c) = c.val := by
      rw [tally_filter, ← Fin.card_Iio]
      exact congrArg _ (Finset.ext (by simp))
    rw [z] at b
    apply (Nat.le_div_iff_mul_le sp).mpr
    exact b.trans (Nat.add_le_add_right
      (le_of_not_gt ((mono_tally_lt h i c).not.mpr (lt_irrefl _))) _)
  · have b := hi (· ≤ c)
    have z : tally (· ≤ c) = c.val+1 := by
      rw [tally_filter, ← Fin.card_Iic]
      exact congrArg _ (Finset.ext (by simp))
    rw [z] at b
    have : i.val < tally (fun j ↦ f j ≤ c) := by
      rw [tally_filter,Tuple.lt_card_le_iff_apply_le_of_monotone h]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul sp,Nat.succ_mul]
    simp only at b; omega

/-- Target color blocks in a row. -/
def block (e : d*s=n) (i : Fin n) : Fin d :=
  ((grid e).symm i).1

lemma block_count (e : d*s=n) (c : Fin d) :
    tally (fun i ↦ block e i = c) = s := by
  unfold block
  rw [tally_equiv (grid e).symm _ (fun p ↦ p.1 = c) (fun _ ↦ Iff.rfl), tally_prod]
  simp [tally_const]

lemma block_mono (e : d*s=n) : Monotone (block e) := by
  intro i j h
  by_contra! l
  exact (not_lt_of_ge h) (by
    rw [← (grid e).apply_symm_apply j, ← (grid e).apply_symm_apply i]
    exact grid_row e l _ _)

variable {col : A → Fin d}

/-- Mix, sort rows, correct boundaries. -/
lemma bins_rows (h : Ready r) (box : Box r.p A)
    (w : Wired col) (l : d+1 ≤ 2^r.p)
    (mix : Mixes r I (Word r.g) col 5 E)
    (e : d*s = 2^r.g) (sp : 0 < s) (margin : 2*(d*E) ≤ s)
    (size : Fintype.card I * 2^r.g ≤ 2^r.p) :
    Bins r (Fintype.card I * 2^r.g * 7) col (fun p : I × Word r.g ↦ block e p.2) := by
  obtain ⟨z,hz⟩ := zones e sp margin
  let t (p : I × Word r.g) := block e p.2
  have near := hz _ (block_mono e) (fun c ↦ (block_count e c).trans_le (Nat.le_add_right ..))
  obtain ⟨f,hf,bal⟩ := mix
  obtain ⟨g,hg,hcorr⟩ := correct h.toPriced box w l
    (by simpa [Word]) (fun p ↦ z p.2) t (fun p ↦ near p.2)
  have run := hf.trans ((switch_wired h box w (by omega)).pow I)
  refine ⟨_, (run.trans hg).mono ?_, fun x shuffle ↦ ?_⟩
  · simp [Word]
    exact le_of_eq (by ring)
  refine hcorr _ (((run.shuffle x).map col).symm.trans shuffle) ?_
  rintro ⟨i,j⟩
  let row (j) := f x (i,j)
  refine hz _ (monotone_arranged col row) (fun c ↦ ?_) j
  rw [(shuffle_arranged col row).count (fun a ↦ col a = c)]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos_iff.mpr ⟨i⟩)
  rw [mul_add]
  refine (bal x i c).trans (le_of_eq ?_)
  rw [← shuffle.count (· = c), tally_prod]
  simp [block_count]

lemma Bins.blocks {k : ℕ} {e : d*s=n} {J : Type}
    (h : Bins r k col (fun p : I × Fin n ↦ block e p.2))
    (u : J ≃ I × Fin s) :
    Bins r k col (Prod.fst : Fin d × J → Fin d) := by
  let swap : Fin d × I × Fin s ≃ I × Fin d × Fin s :=
    ⟨fun x ↦ (x.2.1,x.1,x.2.2), fun x ↦ (x.2.1,x.1,x.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let v := (((Equiv.refl _).prodCongr u).trans swap).trans
    ((Equiv.refl I).prodCongr (grid e))
  have eq : (fun p ↦ block e (v p).2) = Prod.fst := by
    funext p
    exact congrArg Prod.fst ((grid e).symm_apply_apply (p.1,(u p.2).2))
  rw [← eq]
  exact h.reindex v

lemma partition : Partition := by
  intro r t b w sc A _ _ box c wc k lk lp
  let d := 2^b
  let s := d^3
  have e : d*s = 2^r.g := by dsimp [s,d]; rw [sc.span,pow_mul]; ring
  have sp : 0 < s := Nat.pow_pos (Nat.two_pow_pos _)
  let E := t*(1+8*t)*d
  have margin : 2*(d*E) ≤ s := calc
    _ = d^2 * (2*t*(1+8*t)) := by unfold E; ring
    _ ≤ d^2 * d := Nat.mul_le_mul_left _ sc.large
    _ = _ := by unfold s; ring
  let I := Fin (d^(k+1))
  have card : Fintype.card I * s = 2^(b*k+r.g) := by
    dsimp [I]
    rw [Fintype.card_fin,pow_succ,mul_assoc,e,pow_add,pow_mul]
  have total : Fintype.card I * 2^r.g = 2^b * 2^(b*k+r.g) := by
    rw [← card,← e]; exact mul_left_comm ..
  have size : Fintype.card I * 2^r.g ≤ 2^r.p := by
    rw [total,← pow_add]
    exact Nat.pow_le_pow_right (by decide) lp
  have l : 2^b + 1 ≤ 2^r.p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (sc.color.trans sc.wle)
    rw [pow_succ] at this
    have := Nat.two_pow_pos b
    omega
  have bins := bins_rows sc.toReady (box.mono sc.wle) wc l
    (sc.mix box wc k lk) e sp margin size
  exact (bins.blocks (Fintype.equivOfCardEq (by simpa [Word,I,d] using card.symm))).mono
    (by rw [total]; exact Nat.mul_le_mul_left _ (by decide))

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix
