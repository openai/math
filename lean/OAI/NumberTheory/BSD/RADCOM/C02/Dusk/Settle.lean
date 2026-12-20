module
import OAI.NumberTheory.RankCircuits.Momentum.Homogeneous
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Splinter

/-! # Cell settlement via saturation and seal descent -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {α X Y : Type}
variable [Finite α] [Nonempty α]
variable {u : Store S p (α → Cp p)}
variable {r : S.Site} {T : Scene}

variable {F : Frame S} {x : F.M}

open scoped Pointwise


lemma Away.volume_smul {U : Set F.M} (h : Away U) {d : ℝ} (hd : 0 < d) :
    (Λ _).real (d • U) * d = (Λ _).real U := by
  have e : (d • ·) ⁻¹' (d • U) = U :=
    Set.ext (fun q => Set.smul_mem_smul_set_iff₀ hd.ne' U q)
  have g := Measure.map_apply (μ:=Λ F.M)
    (show Measurable (d • ·) by fun_prop) ((h.smul hd).meas)
  rw [map_Λ _ hd, e, Measure.smul_apply, smul_eq_mul] at g
  rw [mul_comm]
  unfold Measure.real
  rw [← g, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le]

namespace Settlement

section
variable {A B : Type} [CommRing A] [CommRing B]
  [Algebra (Cp p) A] [Algebra (Cp p) B]

variable (p r) (k : ℕ) (a : ℝ) (j : ℤ) (g : ℤ → A)

/-- Terminal charge. -/
def charge :=
  ∑ n ∈ Finset.range k, tap p (flat r (scale p j * a)) ((diff p)^[n] g j)

instance : Token (charge p r k a j g) := by unfold charge; infer_instance

lemma free_charge (z) :
    Free (charge p r k a j g) z ↔
    ∀ n < k, Free (tap p (flat r (scale p j * a)) ((diff p)^[n] g j)) z := by
  unfold charge
  exact ⟨fun h n hn => h.weaken (le_token_sum
    (f:=fun n => tap p (flat r (scale p j * a)) ((diff p)^[n] g j)) (Finset.mem_range.mpr hn)),
    fun h => free_sum fun n hn => h n (Finset.mem_range.mp hn)⟩

lemma issue_charge (φ : A →ₐ[Cp p] B) :
    issue φ (charge p r k a j g) = charge p r k a j (φ ∘ g) := by
  simp only [charge, map_sum, issue_tap, map_diff_iter_apply]

end

-- Parameters remain separate to match cell statements.
variable {f : α → Ainf p} {k : ℕ} {U : Set F.M} {a : ℝ}
variable {u' : Store S p (α → Cp p)} {φ : u.B →ₐ[Cp p] u'.B}

variable {j : ℤ} {g : ℤ → u.B}

section
omit [Finite α] [Nonempty α]


variable (F x f k U a) in
def Post (u : Store S p (α → Cp p)) :=
  u.Held (F.site x) f ∧ Test F x f k U a u.val u.r

variable (F x f k U a) in
structure Cert (u : Store S p (α → Cp p)) (j : ℤ) (g : ℤ → u.B) : Prop where
  held : u.Held (F.site x) f
  small : scale p j * a ≤ Real.log p.val
  splinter : ∀ i ∈ Set.Icc (j-(k:ℤ)) j, Splinter u.r (chart F x) (scale p i • U)
    (u.val (fun b => W.ghost i (f b))) (g i)

lemma Cert.push (h : Cert F x f k U a u j g) (e : u.Extends u' φ) :
    Cert F x f k U a u' j (φ ∘ g) where
  held := e.val_free h.held
  small := h.small
  splinter i hi := by rw [← e.val_apply]; exact (h.splinter i hi).push e

lemma post_iff :
    Post F x f k U a u ↔
    ∃ j g, Cert F x f k U a u j g ∧ Free (charge p (F.site x) k a j g) u.r := by
  simp only [free_charge]
  exact ⟨fun ⟨hf,j,g,hj,hg,t⟩ => ⟨j,g,⟨hf,hj,hg⟩,t⟩,
    fun ⟨j,g,h,t⟩ => ⟨h.held,j,g,h.small,h.splinter,t⟩⟩


lemma stable : Store.Stable (Post F x f k U a) := by
  intro u u' φ e
  rw [post_iff,post_iff]
  rintro ⟨j,g,h,t⟩
  exact ⟨_,_,h.push e, by rw [← issue_charge]; exact e.free t⟩

lemma Cert.buy (h : Cert F x f k U a u j g) :
    Post F x f k U a (u.more (charge p (F.site x) k a j g)) := by
  refine post_iff.mpr ⟨j,g,h.push (u.extends_more _),?_⟩
  rw [Store.more_r,add_comm]; exact (free_refl _).more _


/-! ## Execution in saturation -/

end

variable {v : View F x r} {s : Sat u}

structure Exec (v : View F x r) (s : Sat u) (f : α → Ainf p)
    (k : ℕ) (U : Set F.M) (a : ℝ) (j : ℤ) (g : ℤ → s.R) : Prop where
  region : Away U
  small : scale p j * a ≤ Real.log p.val
  reads : ∀ i ∈ Set.Icc (j-(k:ℤ)) j, s.Reads v.place (g i) (W.ghost i (v.wproj s U f))

variable (v s) in
lemma Cert.exec (hU : Away U) (h : Cert F x f k U a u j g) :
    Exec v s f k U a j (s.of ∘ g) where
  region := hU
  small := h.small
  reads i hi := by
    have hf := h.held
    rw [v.here] at hf
    rw [View.wproj_apply, Model.ghost_e _ v.base hU.cell]
    exact (h.splinter i hi).reads v (s.ghost_symbol_reads _ hf i)


variable (v s k) in
lemma execution (hU : Away U) (hf : u.Held (F.site x) f)
    (hj : scale p j * a ≤ Real.log p.val) :
    ∃ g, Exec v s f k U a j g ∧
      ∀ᶠ i in s.lim, Cert F x f k U a (s.v i) j (s.get i ∘ g) := by
  have hf' : u.Held r f := by rwa [← v.here]
  choose g hg ev using fun d => (s.ghost_symbol_reads v.place hf' d).splinter v
    ((hU.smul (scale_pos p d)).cell)
  refine ⟨g,⟨hU,hj,fun d _ => ?_⟩,?_⟩
  · rw [View.wproj_apply, Model.ghost_e _ v.base hU.cell]; exact hg d
  simp only [Sat.get_val] at ev
  exact ((eventually_all_finite (Set.finite_Icc (j-(k:ℤ)) j)).mpr (fun d _ => ev d)).mono
    fun i h => ⟨(s.path i).extd.val_free hf,hj,h⟩


namespace Exec
variable {g : ℤ → s.R} (h : Exec v s f k U a j g)
include h

lemma iter {n} (hn : n < k) :
    s.Reads v.place ((diff p)^[n] g j) (W.ghost j (W.D^[n] (v.wproj s U f))) :=
  Sat.reads_diff_iter _ _ (fun i hi => h.reads i (by rw [Set.mem_Icc] at hi ⊢; omega))

lemma deep (ht : ∀ᶠ i in s.lim,
    Free (charge p (F.site x) k a j (s.get i ∘ g)) (s.v i).r) :
    W.Deep k a (v.wproj s U f) := by
  rw [v.here] at ht
  refine (W.deep_ghost h.small).mpr fun n hn => (h.iter hn).le ?_
  refine ht.mono fun i hi => ?_
  rw [map_diff_iter_apply]
  exact (free_charge ..).mp hi n hn


lemma spend (d : ℕ → ℝ) (hd : ∀ n < k, 0 ≤ d n)
    (hv : ∀ n < k, W.High (a - d n) (W.D^[n] (v.wproj s U f))) :
    s.Spends (fun i => charge p (F.site x) k a j (s.get i ∘ g))
      ((∑ n ∈ Finset.range k, d n) * (Λ _).real U) := by
  unfold charge
  simp only [← map_diff_iter_apply]
  rw [Finset.sum_mul]
  refine Sat.Spends.sum
    (X:=fun n => (s.taps _ _ : s.Bills))
    (c:=fun n => d n * (Λ _).real U) ?_
  intro n hn
  replace hn := Finset.mem_range.mp hn
  have hp := scale_pos p j
  rw [mul_comm (d n), ← h.region.volume_smul hp, mul_assoc]
  refine (h.iter hn).spends v (h.region.smul hp)
    (iter_supp _ v.base h.region.cell (v.wproj_supp s h.region.cell _) n j)
    (mul_nonneg hp.le (hd n hn)) ?_
  rw [← mul_sub]
  exact (W.high_ghost ((mul_le_mul_of_nonneg_left
    (sub_le_self a (hd n hn)) hp.le).trans h.small)).mp (hv n hn)

lemma gratis (hv : W.Deep k a (v.wproj s U f)) :
    s.Spends (fun i => charge p (F.site x) k a j (s.get i ∘ g)) 0 := by
  simpa using h.spend (fun _ => 0) (fun _ _ => le_rfl) (by simpa using W.deep_iff.mp hv)

end Exec



variable (s) in
omit [Finite α] [Nonempty α] in
lemma stage_charge (i) :
    charge p (F.site x) k a j (s.get i ∘ (s.of ∘ g)) =
      issue (s.push i) (charge p (F.site x) k a j g) := by
  rw [issue_charge]
  congr 1
  ext; simp [s.get_of]

variable (v s) in
lemma Post.deep (hU : Away U) (h : Post F x f k U a u) :
    W.Deep k a (v.wproj s U f) := by
  obtain ⟨j,g,e,t⟩ := post_iff.mp h
  refine (e.exec v s hU).deep (.of_forall fun i => ?_)
  rw [stage_charge]
  exact (s.path i).extd.free t

lemma Cert.free (hU : Away U) (e : Cert F x f k U a u j g)
    (h : Post F x f k U a u) :
    Free (charge p (F.site x) k a j g) u.r := by
  inhabit Sat u
  inhabit View F x (F.site x)
  have t := (e.exec (default : View F x (F.site x)) (default : Sat u) hU).gratis
    (h.deep _ _ hU)
  simp only [stage_charge] at t
  simpa [Free] using t.descend

lemma Cert.seal (hU : Away U) (e : Cert F x f k U a u j g) :
    u.Seal (Post F x f k U a) (charge p (F.site x) k a j g) := by
  refine Store.Seal.of_buy stable (token_nn _) ?_ e.buy
  intro w φ g h
  rw [issue_charge]
  exact (e.push g).free hU h


lemma exists_seal (hU : Away U) (hf : u.Held (F.site x) f) :
    ∃ z, u.Seal (Post F x f k U a) z := by
  obtain ⟨j,hj⟩ := W.exists_bound p a
  let s : Sat u := Classical.ofNonempty
  obtain ⟨g,_,h⟩ := execution k (Classical.ofNonempty : View F x (F.site x)) s hU hf hj
  obtain ⟨i,e⟩ := h.exists
  exact (s.path i).descent stable ⟨_,e.seal hU⟩


open Store

omit [Finite α] [Nonempty α] in
lemma lower (z) :
    CellLower F x f k U a z ↔ (root 0).Entails (Post F x f k U a) z := by
  constructor
  · intro h u φ e hp
    have eq : φ = u.val := e.val
    rw [eq]
    exact h _ _ hp.1 hp.2
  · intro h B _ _ φ r hf ht
    exact h (Store.mk _ φ r).fromRoot ⟨hf,ht⟩

omit [Finite α] [Nonempty α] in
lemma stamp_entailed : (root 0).Entails (Post F x f k U a) (stamp S p (F.site x) f) :=
  (lower _).mp (fun _ _ h _ => h)


lemma root_seal (hU : Away U) :
    (root 0).Seal (Post F x f k U a) (cell F x f k U a) := by
  let m := stamp S p (F.site x) f
  have ez : ∃ z, (root 0).Seal (Post F x f k U a) z := by
    have hf : ((root 0).more m).Held (F.site x) f := by
      simpa [Held,Has] using free_refl m
    obtain ⟨y,hy⟩ := exists_seal (k:=k) (a:=a) hU hf
    exact ⟨_,hy.add stable (token_nn m) stamp_entailed⟩
  obtain ⟨z,hz⟩ := ez
  have hg : IsGreatest {z | CellLower F x f k U a z} z :=
    ⟨(lower _).mpr hz.sound, fun _ h => hz.root_ge ((lower _).mp h)⟩
  have hc : IsGreatest {z | CellLower F x f k U a z} (cell F x f k U a) :=
    chooseToken_spec ⟨z,hg,hz.token⟩
  rwa [hc.unique hg]

lemma Cert.eq (hU : Away U) (e : Cert F x f k U a u j g) :
    u.r + charge p (F.site x) k a j g =
      u.r + issue u.val (cell F x f k U a) :=
  (e.seal hU).eq ((root_seal hU).push u.fromRoot)

end Settlement



open Settlement

variable {f : α → Ainf p} {U : Set F.M} {k : ℕ} {a : ℝ}

lemma stamp_le_cell (hU : Away U) :
    stamp S p (F.site x) f ≤ cell F x f k U a :=
  (root_seal hU).root_ge stamp_entailed

namespace View
variable (v : View F x r) (s : Sat u)

/-- Paying for a cell ledger by the sum of valuation deficits through k digits. -/
lemma pay_cell (hU : Away U) (hf : u.Held (F.site x) f)
    (d : ℕ → ℝ) (hd : ∀ n < k, 0 ≤ d n)
    (hv : ∀ n < k, W.High (a - d n) (W.D^[n] (v.wproj s U f))) :
    u.r + issue u.val (cell F x f k U a) ≤
      u.r + cash ((∑ n ∈ Finset.range k, d n) * (Λ _).real U) := by
  obtain ⟨_,hj⟩ := W.exists_bound p a
  obtain ⟨_,e,h⟩ := execution k v s hU hf hj
  exact Sat.Spends.root ((e.spend d hd hv).le (h.mono fun i c => (c.eq hU).ge))


/-- Uniform gap version of `pay_cell`. -/
lemma pay_cell_uniform (hU : Away U) (hf : u.Held (F.site x) f)
    {d : ℝ} (hd : 0 ≤ d) (hv : W.Deep k (a-d) (v.wproj s U f)) :
    u.r + issue u.val (cell F x f k U a) ≤
      u.r + cash (k * d * (Λ _).real U) := by
  simpa using v.pay_cell s hU hf (fun _ => d) (fun _ _ => hd) (W.deep_iff.mp hv)

/-- Exact saturation semantics of having a cell ledger. -/
lemma has_cell (hU : Away U) :
    u.Has (cell F x f k U a) ↔
      u.Held (F.site x) f ∧ W.Deep k a (v.wproj s U f) := by
  constructor
  · intro h
    have hf : u.Held (F.site x) f := h.weaken (stamp_le_cell hU)
    obtain ⟨_,hj⟩ := W.exists_bound p a
    obtain ⟨_,e,g⟩ := execution k v s hU hf hj
    exact ⟨hf, e.deep (g.mono fun i c =>
      (c.eq hU).le.trans ((s.path i).extd.val_free h))⟩
  · rintro ⟨hf,hv⟩
    simpa [Store.Has,Free] using
      v.pay_cell_uniform (a:=a) (k:=k) s hU hf (le_refl 0) (by simpa)

lemma cell_le {z : Ledger S p α} [Token z] (s : Sat (Store.root z)) (hU : Away U) :
    cell F x f k U a ≤ z ↔
      stamp S p (F.site x) f ≤ z ∧ W.Deep k a (v.wproj s U f) := by
  rw [← Store.root_has, v.has_cell s hU, Store.Held,Store.root_has]

end View


/-- Cell commutes with precomposition (restriction of the seal). -/
lemma pre_cell {β : Type} [Finite β] [Nonempty β] (i : β → α) (hU : Away U) :
    pre i (cell F x f k U a) = cell F x (f ∘ i) k U a := by
  let w : Store S p (α → Cp p) := Store.mk _ (Aero.along i) 0
  let P := Post F x f k U a
  have stamp_map : issue w.val (stamp S p (F.site x) f) = stamp S p (F.site x) (f ∘ i) :=
    pre_stamp ..
  have low (z : Ledger S p β) :
      w.Entails P z ↔ (Store.root 0).Entails (Post F x (f ∘ i) k U a) z := by
    rw [← lower]
    constructor
    · intro h B _ _ φ r hf ht
      rw [← stamp_map, issue_issue] at hf
      let u := Store.mk _ (φ.comp w.val) r
      have e : w.Extends u φ := ⟨rfl,r,by simp [u,w]⟩
      exact h e ⟨hf,ht⟩
    · intro h u φ e hp
      obtain ⟨hf,ht⟩ := hp
      rw [Store.Held,Store.Has, ← e.val, ← issue_issue, stamp_map] at hf
      rw [← e.val] at ht
      exact h _ _ hf ht
  have h : w.Seal P (pre i (cell F x f k U a)) :=
    (root_seal hU).push w.fromRoot
  refine le_antisymm ((root_seal hU).root_ge ((low _).mp h.sound)) ?_
  simpa [w] using h.ge ((low _).mpr (root_seal hU).sound)
