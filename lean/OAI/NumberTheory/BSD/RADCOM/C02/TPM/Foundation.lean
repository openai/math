module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Bench
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Fiscal
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Completing the almanac, assuming Bonus

It remains to prove the context offer estimate. Use Fiscal with a
shelf of the piece tensors each multiplied by an extra shared label
on the original (non-context) sites. At powers, take the standard
grouping by word type; each group can be realized at the required cost.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)
open OAI.NumberTheory.RankCircuits
open scoped Classical

variable {K S X Y I : Type} [Field K]
variable [Finite X] [Finite Y] [Fintype I]

abbrev pass (K : Type) [Field K] (s : Finset S) (I : Type) [Finite I] :=
  (Raw.label K (fun i : s => i.val) I).obj

lemma Till.sum_pick (q : Till K) (F : I → X → K) (hne : ∑ i, F i ≠ 0) :
    ∃ i, F i ≠ 0 ∧ q.ν (∑ j, F j) ≤ q.ν (F i) + logsize I := by
  let s := Finset.univ.filter (fun i => F i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    exact hne (Finset.sum_eq_zero (fun i hi => of_not_not (fun e =>
      h ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩⟩)))
  obtain ⟨i,hi,w⟩ := Finset.exists_max_image s (fun i => q.ν (F i)) hs
  exact ⟨i,(Finset.mem_filter.mp hi).2,q.sum F hne
    (fun j e => w j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))⟩

namespace Batch

abbrev Word (I : Type) (n : ℕ) := Fin n → I
abbrev Count (I : Type) (n : ℕ) := I → Fin (n+1)

variable {n : ℕ}

def row (F : I → X → K) (d : Count I n) (w : Word I n) :=
  if wordType w = d then tpi (fun j => F (w j)) else 0

def group (F : I → X → K) (d : Count I n) :=
  ∑ w : Word I n, row F d w

def split (n : ℕ) {T : X → K} (F : I → X → K) (e : ∑ i, F i = T) :
    Split (tpow T n) where
  I := Count I n
  piece := group F
  total := by
    unfold group row
    rw [Finset.sum_comm, ← e]
    ext x
    simp [tpow,Fintype.prod_sum]

lemma size_bound : logsize (Count I n) ≤ Nat.card I * overhead n := by
  unfold Count
  rw [logsize_fun,logsize,Nat.card_fin,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (overhead_log n) (Nat.cast_nonneg _)

lemma pick [Nonempty I] (q : Till K) {F : I → X → K} {d : Count I n}
    (h : group F d ≠ 0) :
    ∃ w : Word I n, wordType w = d ∧ (∀ j, F (w j) ≠ 0) ∧
      q.ν (group F d) ≤ ∑ j, (q.ν (F (w j)) + logsize I) := by
  obtain ⟨w,z,b⟩ := q.sum_pick (row F d) h
  have hw : wordType w = d := by_contra fun e => z (ite_eq_right e)
  have eq : row F d w = tpi (fun j => F (w j)) := ite_eq_left hw
  rw [eq] at z b
  have nz (j) : F (w j) ≠ 0 := by
    intro e
    exact z (funext fun x => Finset.prod_eq_zero (Finset.mem_univ j) (by simp [e]))
  rw [q.ν_tpi nz,logsize_pow] at b
  exact ⟨w,hw,nz,by simpa only [Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using! b⟩

lemma row_res (F : I → X → K) (L : Layout S X)
    {d : Count I n} {w} (hw : wordType w = d) (w') :
    (L.pow n).Res (tpi (fun j => F (w j))) (L.pow n) (row F d w') := by
  unfold row
  split
  · rename_i e
    rw [← entry_res,entry_pi,entry_pi]
    obtain ⟨p,hp⟩ := perm_of_wordType_eq (hw.trans e.symm)
    rw [Fintype.prod_equiv p (fun j => entry L (F (w j))) (fun j => entry L (F (w' j)))
      (fun j => by rw [hp])]
  · rw [← entry_res, show entry (L.pow n) (0 : (Fin n → X) → K) = 0 from Raw.obj_zero.mpr rfl]
    exact .zero _

lemma res (F : I → X → K) (L : Layout S X) (s : Finset S) (hL : L.supp ⊆ s)
    {d : Count I n} {w} (hw : wordType w = d) :
    Obj.Res ((∏ j, entry L (F (w j))) * pass K s I ^ n)
      (entry (L.pow n) (group F d)) := by
  have hs := (L.supp_pow n).trans hL
  rw [← entry_pi,pass, Raw.label_pow]
  rw [show group F d = fun x => ∑ w', row F d w' x from funext fun _ => Finset.sum_apply ..]
  exact Layout.res_sum_shared s hs hs (row_res F L hw)

lemma contextual (C : Y → K) (N : Layout S Y) (F : I → X → K) (L : Layout S X)
    (s : Finset S) (hL : L.supp ⊆ s)
    {d : Count I n} {w} (hw : wordType w = d) :
    Obj.Res (∏ j, (entry N C * entry L (F (w j))) * pass K s I)
      (entry ((N.prod L).pow n) (group (fun i => tmul C (F i)) d)) := by
  have eq : entry ((N.prod L).pow n) (group (fun i => tmul C (F i)) d) =
      entry N C ^ n * entry (L.pow n) (group F d) := by
    rw [← entry_pow,← entry_mul]
    refine entry_iso
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Y) (fun _ => X))
      (fun _ _ _ h => ⟨fun j => (h j).1,fun j => (h j).2⟩) ?_
    intro x
    change _ = tpow C n (fun j => (x j).1) * group F d (fun j => (x j).2)
    simp only [group, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    unfold row
    split <;> simp [tpow,Finset.prod_mul_distrib]
  rw [eq,Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,mul_assoc]
  exact (Obj.Res.refl _).mul (res F L s hL hw)

end Batch

variable [MetricSpace S] [Zero S] [SMul ℝ S]

lemma approval (q : Till K) (N : Layout (Pages S) Y) (L : Layout (Pages S) X)
    {s : Finset (Pages S)} (hL : L.supp ⊆ s) {C : Y → K} {T : X → K} (hc : C ≠ 0)
    {τ b : ℝ} (hτ : 0 ≤ τ)
    (offer : Offer T
      (fun U => rate (entry N C * entry L U) - rate (entry N C * entry L T))
      τ (postage rad s τ) q.σ q.v b) :
    Approved q τ (N.prod L) (tmul C T)
      (rate (entry N C * entry L T) + (b + τ * q.ν C)) := by
  obtain ⟨z,h⟩ := offer
  let cap := rate (entry N C * entry L T) + (b + τ * q.ν C)
  let piece i := entry N C * entry L (z.piece i)
  let item i := piece i * pass K s z.I
  let F i := tmul C (z.piece i)
  have each (i) :
      ∃ p, Cert (item i) p ∧
        (F i ≠ 0 → p + τ * (q.ν (F i) + logsize z.I) ≤ cap) := by
    by_cases hz : F i = 0
    · obtain ⟨p,hp⟩ := Cert.possible (item i)
      exact ⟨p,hp,fun e => (e hz).elim⟩
    have nz : z.piece i ≠ 0 := fun e => hz (by ext; simp [F,e])
    let p := cap - τ * (q.ν (F i) + logsize z.I)
    let charge := (∑ x ∈ s, rad x) * logsize z.I
    have label : Cert (pass K s z.I) charge := by
      unfold charge
      rw [← Finset.sum_attach s rad]
      exact Cert.label (K := K) (fun i : s => i.val) z.I
    have buy : Cert (piece i) (p - charge) := by
      apply Rate.cert
      have w : rate (piece i) - rate (entry N C * entry L T) + τ * q.ν (z.piece i) +
          postage rad s τ * logsize z.I < b := h i nz
      have extra : 0 ≤ ((s.card : ℝ) + 1) * τ * logsize z.I :=
        mul_nonneg (by positivity) (logsize_nn _)
      unfold postage at w
      unfold p F cap charge
      rw [q.ν_tmul hc nz]
      linarith only [w,extra]
    exact ⟨p, by simpa only [sub_add_cancel] using buy.mul label,
      fun _ => le_of_eq (sub_add_cancel ..)⟩
  choose price hp total using each
  have sum : ∑ i, F i = tmul C T := by
    ext; simp only [Finset.sum_apply,F,tmul_apply, ← Finset.mul_sum]
    rw [← Finset.sum_apply,z.total]
  refine ⟨⟨z.I,item,price,hp⟩,(Nat.card z.I : ℝ),by positivity,fun n =>
    ⟨Batch.split n F sum, Batch.size_bound, ?_⟩⟩
  intro d hn
  obtain ⟨w,hw,nz,m⟩ := Batch.pick q (F := F) (d := d) hn
  refine ⟨w, Batch.contextual C N z.piece L s hL hw, ?_⟩
  change ∑ j, price (w j) ≤ n * cap - τ * q.ν (Batch.group F d)
  rw [le_sub_iff_add_le]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left m hτ)).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => total _ (nz j))

public theorem foundation (bonus : Bonus) : AlmanacThm := by
  intro K S _ _ _ _ _ G r
  refine ⟨{
    rate := rate
    mono := Rate.mono r
    mul := Rate.mul r
    sq := Rate.square r
    dbl := Rate.dbl r G
    flat := Rate.flat r
    stitch := Rate.stitch r
    contact := Rate.lower (bonus K S G r)
    weak := ?_ }⟩
  intro X Y _ _ N L s _ hL C T hc ht ic it τ hτ σ vs team cap offer
  have h := fiscal r (N.prod L) (OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero hc ht) (fun _ => (ic _).mul (it _))
    hτ σ team
    (fun v => rate (entry N C * entry L T) + (cap v + τ * v.mass (v.emb σ ∘ C)))
    (fun v hv nh => approval ⟨σ,v,nh⟩ N L hL hc hτ (offer v hv))
  rwa [entry_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    le_add_iff_nonneg_right] at h

end OAI.NumberTheory.BSD.RADCOM.TPM
