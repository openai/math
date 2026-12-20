module
public import OAI.NumberTheory.BSD.C02.Entropy.Incarnation
public import OAI.NumberTheory.BSD.C02.Entropy.Request
import OAI.NumberTheory.BSD.C02.Entropy.Decode
public import OAI.NumberTheory.BSD.C02.Model.LatFacts
import OAI.NumberTheory.BSD.C02.Entropy.ModelMetric
public import OAI.NumberTheory.BSD.C02.Entropy.ActiveAPI
public import OAI.NumberTheory.BSD.C02.Model.SlotFacts
import OAI.NumberTheory.BSD.C02.Tape.Operations
public import OAI.NumberTheory.BSD.C02.Tape.ReadAPI
import OAI.NumberTheory.BSD.C02.Entropy.SlotRadix
import OAI.NumberTheory.BSD.C02.Entropy.PageOps
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

namespace OAI.NumberTheory.BSD.C02.Width
noncomputable section
open HeckeWeil.AR HeckeWeil.Ent ShaFiniteness.Stage.Obj

variable {s : Scale} {K : NF} {P : FullPages s.ent K}
variable (T : Target K s)

private abbrev slot {v : K.Pl} (t : Tower v) (k : ℕ) (D : ℝ) :=
  t.slot T.le T.X k T.B {T.σ} D

variable {v : K.Pl} {t : Tower v}

private theorem len_sent [ActiveAPI] (S : Stencil P t) (N : Modulus)
    (ha : T.B.h * Real.log v.1.val ≤ N.w)
    {D k} (hD : 0 ≤ D) (he : Enough v.1 k T.B D) :
    len (S.send D N (slot T t k D)) = D * T.mass := by
  rw [S.active T.le T.X N hD T.B {T.σ} he ha, Finset.card_singleton,
    Nat.cast_one, mul_one, Target.mass, mul_assoc]

private theorem mass_le [ActiveAPI] (S : Stencil P t)
    {N : Modulus} (ha : T.B.h * Real.log v.1.val ≤ N.w)
    {x : P.G.Cut (T.lab N)} (h : S.Fits T N x) :
    T.mass ≤ len x := by
  obtain ⟨k,hk⟩ := (eventually_enough v.1 T.B 1).exists
  have g := len_mono (h 1 zero_lt_one k hk)
  rwa [len_sent T S N ha zero_le_one hk, P.len_spec, max_eq_left zero_le_one,
    one_mul, one_mul] at g

variable {T} {p : Nat.Primes} {N W : Modulus}

private def radix (p : Nat.Primes) (W N : Modulus) (T : Target K s) :=
  Tbl.radix (T.X.base T.F) ℤ p (W.w-N.w)

private structure Transfer (p : Nat.Primes) (T : Target K s) (W N : Modulus)
    (f : Value (T.lab N) (T.lab W)) : Prop where
  le : N.w ≤ W.w
  quasi : Quasi f
  tiny (M : Modulus) :
    Tiny ((T.X.base T.F).read W M ∘ₑ f -
      (radix p W N T).dmap M ∘ₑ (T.X.base T.F).read N M)

namespace Transfer

variable {f : Value (T.lab N) (T.lab W)} (h : Transfer p T W N f)
include h

private theorem map_send [ReadAPI] (S : Stencil P t)
    (k : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ((P.L v D).map f).map (S.send D W (slot T t k D)) =
      S.send D N ((slot T t k D).comap (radix p W N T)) := by
  unfold Stencil.send
  rw [← Hom.comp_map,
    ← Book.map_comp _ (ReadAPI.quasi_read ..) h.quasi,
    Book.map_congr _ (h.tiny _),
    Book.map_comp _ (Tbl.quasi_dmap ..) (ReadAPI.quasi_read ..),
    Hom.comp_map, S.map_cut hD _ _ (t.anchor_le_slot ..)]

variable [ReadAPI] [SlotFacts] {y : P.G.Cut (T.lab W)}

private theorem fits (S : Stencil P t) (hne : p ≠ v.1) (hy : S.Fits T W y) :
    S.Fits T N ((P.G.map f).map y) := by
  intro D hD k hk
  have g := ((P.L v D).map f).map_mono (hy D hD k hk)
  rw [h.map_send S k hD.le, radix, Tower.Lat.comap_radix_other _ hne] at g
  exact g.trans (P.map_spec_le ..)

private theorem len_map_spec [ActiveAPI] (S : Stencil P t) (hv : v.1 = p)
    (hy : S.Fits T W y)
    (hylen : len y = T.mass) (hW : T.B.h * Real.log p.val ≤ W.w)
    {D : ℝ} (hD : 0 < D)
    (hlong : (W.w-N.w + T.B.h * Real.log p.val) * T.B.band.upper < D) :
    len (((P.L v D).map f).map (P.spec v D y)) ≤
      D * T.mass - (W.w-N.w) * T.X.mult * T.B.M := by
  subst p
  obtain ⟨k,hk⟩ := (eventually_enough v.1 T.B D).exists
  have e := eq_of_len_eq (hy D hD k hk) (by
    rw [len_sent T S W hW hD.le hk, P.len_spec, max_eq_left hD.le, hylen])
  rw [← e, h.map_send S k hD.le]
  refine (S.len_send_le ..).trans_eq ?_
  rw [radix, t.col_comap_radix_slot T.le T.X {T.σ} hD.le hk
      (sub_nonneg.mpr h.le) hlong,
    t.col_slot T.le T.X {T.σ} hD.le hk, Finset.card_singleton,
    Nat.cast_one, mul_one, mul_one, Target.mass, mul_assoc]

end Transfer

private theorem loss_bound (P : FullPages s.ent K) (p : Nat.Primes)
    {A B : Reg s.ent} (f : Value A B) (y : P.G.Cut B)
    (D : ℝ) (hD : 0 ≤ D) (δ : ℝ)
    (h : ∀ v : K.Pl, v.1 = p →
      len (((P.L v D).map f).map (P.spec v D y)) ≤
        D * len ((P.G.map f).map y) - δ) :
    P.cost ((P.G.map f).map y) + ↑δ ≤ P.cost y := by
  let i : RankCircuits.FinEmb K p ↪ K.Pl :=
    ⟨fun j ↦ ⟨p,j⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
  let s := Finset.univ.map i
  have loss (v : K.Pl) (hv : v.1 = p) : δ ≤ P.loss v D f y ⊥ := by
    rw [P.loss_eval, P.spec_bot, max_eq_left hD]
    simp only [gap, inf_bot_eq, len_bot, sub_zero]
    exact le_sub_comm.mp (h v hv)
  have sδ : δ ≤ ∑ v ∈ s, K.wt v * P.loss v D f y ⊥ := by
    rw [Finset.sum_map]
    nth_rw 1 [← one_mul δ, ← K.sum_wt p, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (loss (i j) rfl) (K.wt_pos _).le
  have g := P.loss_le f y ⊥ s (fun _ ↦ D)
  rw [bot_sup_eq, P.cost_bot, add_zero] at g
  refine le_trans (add_le_add (le_add_of_nonneg_left (P.cost_nonneg _))
    (WithTop.coe_le_coe.mpr sδ)) g

private theorem exists_two (K : NF) : ∃ v : K.Pl, v.1.val = 2 := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨σ,-⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((K.sum_wt p).trans_ne one_ne_zero)
  exact ⟨⟨p,σ⟩,rfl⟩

private theorem narrow [ReadAPI] [SlotFacts] [ActiveAPI]
    (C : ℝ) (a : ∀ v : K.Pl, Tower v) (hp : 2 < p.val)
    (S : ∀ v ∈ K.seg p, Stencil P (a v))
    (hNW : N.w ≤ W.w)
    (hN : T.B.h * Real.log 2 ≤ N.w)
    (hW : T.B.h * Real.log p.val ≤ W.w)
    (y : P.G.Cut (T.lab W))
    (hly : len y = T.mass)
    (hcy : P.cost y ≤ ↑(T.price C W.w))
    (hy : ∀ v hv, (S v hv).Fits T W y) :
    ∃ x : P.G.Cut (T.lab N), len x = T.mass ∧ P.cost x ≤ ↑(T.price C N.w) ∧
      ∀ v (hv : v ∈ K.inner p), (S v (Nat.le_of_lt hv)).Fits T N x := by
  obtain ⟨f,hq,ht⟩ := ReadAPI.width_read (T.X.base T.F) p hNW
  have h : Transfer p T W N f := ⟨hNW,hq,ht⟩
  let x := (P.G.map f).map y
  have hx v (hv : v ∈ K.inner p) : (S v (Nat.le_of_lt hv)).Fits T N x :=
    h.fits _ (fun e ↦ (ne_of_gt (show v.1.val < p.val from hv)) (congrArg Subtype.val e)) (hy v _)
  have hl : len x = T.mass := by
    refine le_antisymm (((P.G.map f).len_map_le y).trans_eq hly) ?_
    obtain ⟨v,hv⟩ := exists_two K
    refine mass_le T _ ?_ (hx v (hv.trans_lt hp))
    rwa [hv, Nat.cast_ofNat]
  refine ⟨x,hl,?_,hx⟩
  obtain ⟨D,hD⟩ := exists_gt (max 0
    ((W.w-N.w + T.B.h * Real.log p.val) * T.B.band.upper))
  obtain ⟨hD,hlong⟩ := max_lt_iff.mp hD
  let δ := (W.w-N.w) * T.X.mult * T.B.M
  have g : P.cost x + ↑δ ≤ P.cost y := by
    apply loss_bound P p f y D hD.le
    intro v hv
    have hvm : v ∈ K.seg p := le_of_eq (congrArg Subtype.val hv)
    rw [hl]
    exact h.len_map_spec (S v hvm) hv (hy v hvm) hly hW hD hlong
  apply (WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := δ))).mp
  rw [← WithTop.coe_add, show T.price C N.w + δ = T.price C W.w by
    unfold Target.price δ; ring]
  exact g.trans hcy

end
end OAI.NumberTheory.BSD.C02.Width

/-!
# Recognition and categorical packet transfer

Assumes an incarnation of the pages, and that the pictures realize
stencils. Both inputs will be supplied independently.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Incarnation

open HeckeWeil.AR HeckeWeil.Ent

variable [SysAPI] [ImageAPI] {s : Scale} {K : NF}
variable {M : Sys s.ent K.wt} [M.FullEA] (P : Incarnation M)
variable {a : ∀ v : K.Pl, Tower v}

/-- A stencil displays the given picture at this place. -/
def Displays (b : Pictures (diorama s a) M)
    {v : K.Pl} (S : Stencil P.full (a v)) : Prop :=
  ∀ {X : Coord s} {k} (U : (a v).Lat X k),
    (S.display U).val = b v (X,k) U

variable [ReadAPI] {b : Pictures (diorama s a) M}
variable (T : Target K s) (N : Modulus)

private abbrev localSlot (a : ∀ v : K.Pl, Tower v)
    (T : Target K s) (v : K.Pl) (k : ℕ) (D : ℝ) :=
  (a v).slot T.le T.X k T.B {T.σ} D

private theorem emits_test_iff {v : K.Pl} (S : Stencil P.full (a v))
    (hs : P.Displays b S)
    (D : ℝ) (k : ℕ)
    {z : M.L v (T.lab N)} (hz : Lower z 0) :
    Emit z ((T.X.base T.F).read N (.digit v.1 k))
      (b v (T.X.base T.F,k) (localSlot a T v k D)) ↔
    Emit z (Value.id _) (P.loc (S.send D N (localSlot a T v k D))).val := by
  have q := ReadAPI.quasi_read (T.X.base T.F) N (.digit v.1 k)
  have e : P.loc (S.cut D (localSlot a T v k D)) =
      S.display (localSlot a T v k D) :=
    S.loc_cut ((a v).anchor_le_slot ..)
  rw [Stencil.send, P.loc_map q, e, ← hs _, q.emit_pull hz]
  rfl

variable {C : ℝ}

private theorem spec_test_iff {v : K.Pl} (S : Stencil P.full (a v))
    (hs : P.Displays b S) (D : ℝ) (k : ℕ)
    (X : P.G.Cut (T.lab N)) :
    Emit (M.R v (dil D (ind (P.e _ X)).val))
      ((T.X.base T.F).read N (.digit v.1 k))
      (b v (T.X.base T.F,k) (localSlot a T v k D)) ↔
    S.send D N (localSlot a T v k D) ≤ P.spec v D X := by
  have e : M.R v (dil D (ind (P.e _ X)).val) =
      (P.loc (P.spec v D X)).val := by rw [P.loc_spec]; rfl
  have h := (Em.lower_iff (P.loc (P.spec v D X)) 0).mpr (P.cap_loc _).1
  rw [e, P.emits_test_iff T N S hs D k h, Em.emit_iff, P.loc_le_loc]

private theorem answer_iff (C : ℝ) (V : Set K.Pl)
    (S : ∀ v ∈ V, Stencil P.full (a v))
    (hs : ∀ v hv, P.Displays b (S v hv)) :
    (∃ x, (T.request a C N).Answer b V x) ↔
    ∃ X : P.G.Cut (T.lab N), len X = T.mass ∧
      P.cost X ≤ ↑(T.price C N.w) ∧ ∀ v hv, (S v hv).Fits T N X := by
  constructor
  · rintro ⟨x,hx⟩
    let y : Em M.G (T.lab N) :=
      IsEmitter.em (x := x) ⟨hx.emits_self, 0, 1, hx.lower, hx.upper⟩
    have hy : IsInd y := by
      refine ⟨?_, (Em.upper_iff y 1).mp hx.upper, ?_⟩
      · simpa only [anchor_zero] using (Em.lower_iff y 0).mp hx.lower
      · rw [← Em.size_val, ← Em.len_val]
        exact hx.size_sq.trans hx.length.symm
    obtain ⟨X,hX⟩ := (P.e _).toOrderIso.surjective (cut y 1)
    have e : (ind (P.e _ X)).val = x := by rw [hX, ind_cut_one hy]; rfl
    refine ⟨X, ?_, ?_, fun v hv D hD k hk ↦ ?_⟩
    · rw [← (P.e _).len_eq X, ← len_ind, ← Em.len_val, e]
      exact hx.length
    · rw [P.cost_eq, Sys.emH, e]
      exact hx.price
    · rw [← P.spec_test_iff T N (S v hv) (hs v hv) D k X, e]
      exact hx.emits v hv D hD _ _ _ (.mk k hk)
  · rintro ⟨X,hl,hc,hf⟩
    have hi := isInd_ind (P.e _ X)
    have el : len (ind (P.e _ X)) = T.mass := by rw [len_ind, (P.e _).len_eq, hl]
    refine ⟨(ind (P.e _ X)).val,
      { lower := (Em.lower_iff _ 0).mpr (by rw [anchor_zero]; exact hi.1)
        upper := (Em.upper_iff _ 1).mpr hi.2.1
        emits_self := (Em.emit_iff ..).mpr le_rfl
        length := (Em.len_val _).trans el
        price := (P.cost_eq _).ge.trans hc
        size_sq := ?_
        emits := ?_ }⟩
    · change size (ind (P.e _ X)).val ^ 2 = T.mass
      rw [Em.size_val]
      exact hi.2.2.trans el
    · intro v hv D hD i y f h
      cases h with
      | mk k hk =>
        exact (P.spec_test_iff T N (S v hv) (hs v hv) D k X).mpr (hf v hv D hD k hk)

theorem atlas_packet (C : ℝ) (S : ∀ v, Stencil P.full (a v))
    (hs : ∀ v, P.Displays b (S v))
    (ha : ∀ r ∈ targets C s a, ∃ x, Request.Answer r b Set.univ x)
    (hw : T.B.h * Real.log 2 < N.w) :
    ∃ X : P.G.Cut (T.lab N), len X = T.mass ∧
      P.cost X ≤ ↑(T.price C N.w) ∧ ∀ v, (S v).Fits T N X := by
  obtain ⟨X,hX⟩ := (P.answer_iff T N C Set.univ (fun v _ ↦ S v)
    (fun v _ ↦ hs v)).mp (ha _ ⟨T,N,hw,rfl⟩)
  exact ⟨X,hX.1,hX.2.1,fun v ↦ hX.2.2 v trivial⟩

variable [ActiveAPI]

private theorem weak_local_exact {v : K.Pl} (S : Stencil P.full (a v))
    (hs : P.Displays b S)
    (ha : T.B.h * Real.log v.1.val ≤ N.w)
    {x : M.G (T.lab N)} {z : ℝ → M.L v (T.lab N)}
    (hz : (T.request a C N).WeakLocal b v x z) (D : ℝ) (hD : 0 < D) :
    size (z D)^2 = D^2 * T.mass ∧
    len (z D) = D * T.mass ∧
    Upper (z D) D ∧ Emit (z D) (Value.id _) (z D) := by
  obtain ⟨k,hk⟩ := (eventually_enough v.1 T.B D).exists
  let U := S.send D N (localSlot a T v k D)
  let y := P.loc U
  have lo : 0 ≤ y := by simpa only [anchor_zero] using (P.cap_loc U).1
  have h : Emit (z D) (Value.id _) y.val :=
    (P.emits_test_iff T N S hs D k (hz.lower D hD)).mp
      (hz.emits D hD _ _ _ (.mk k hk))
  have el : len U = D * T.mass := (S.active T.le T.X N hD.le T.B {T.σ} hk ha).trans
    (by rw [Finset.card_singleton, Nat.cast_one, mul_one, mul_assoc, Target.mass])
  have es : size y ^ 2 = D ^ 2 * T.mass :=
    (S.active_size_sq T.le T.X N hD.le T.B {T.σ} hk ha).trans
    (by rw [Finset.card_singleton, Nat.cast_one, mul_one, mul_assoc, Target.mass])
  have bd : size (z D)^2 ≤ D^2 * T.mass := hz.bound D hD
  have e : z D = y.val := by
    rw [← dist_eq_zero, ← sq_eq_zero_iff]
    linarith [sq_nonneg (dist (z D) y.val), h.fresh lo]
  rw [e, Em.size_val, Em.len_val, Em.upper_iff, Em.emit_iff]
  exact ⟨es, (P.len_loc U).trans el,
    (P.cap_loc U).2.trans_eq (congrArg anchor (max_eq_left hD.le)), le_rfl⟩

private theorem weak_answer (V : Set K.Pl) (hne : V.Nonempty)
    (S : ∀ v ∈ V, Stencil P.full (a v))
    (hs : ∀ v hv, P.Displays b (S v hv))
    (ha : ∀ v ∈ V, T.B.h * Real.log v.1.val ≤ N.w)
    (h : (T.request a C N).Weak b V) :
    ∃ x, (T.request a C N).Answer b V x := by
  obtain ⟨x,hx,hw⟩ := h
  choose z hz using hw
  have facts v hv := P.weak_local_exact T N (S v hv) (hs v hv) (ha v hv) (hz v hv)
  have e v hv := (hz v hv).specialization (fun D hD ↦ (facts v hv D hD).1)
  have hn : M.h x ≠ ⊤ := (hx.trans_lt (WithTop.coe_lt_top _)).ne
  obtain ⟨v,hv⟩ := hne
  have g := facts v hv 1 zero_lt_one
  -- e is typed with request.lab, so convert outputs rather than z's type
  refine ⟨x,hx,M.lower_of_dil hn (K.wt_pos v) ?_,
    M.upper_of_dil hn (K.wt_pos v) ?_,
    M.emit_of_dil hn hn (K.wt_pos v) ?_,?_,?_,?_⟩
  · intro D hD
    rw [← e v hv D hD]
    exact (hz v hv).lower D hD
  · intro D hD
    rw [← e v hv D hD]
    exact (facts v hv D hD).2.2.1
  · intro D hD
    rw [← e v hv D hD]
    exact (facts v hv D hD).2.2.2
  · have hl : size (z v hv 1) ^ 2 = 1 ^ 2 * (T.request a C N).mass := g.1
    rwa [e v hv 1 zero_lt_one, dil_one, Sys.R, Mor.size, one_pow, one_mul] at hl
  · have hl : len (z v hv 1) = 1 * (T.request a C N).mass := g.2.1
    rwa [e v hv 1 zero_lt_one, dil_one, Sys.R, Mor.len, one_mul] at hl
  · intro u hu D hD i y f hj
    rw [← e u hu D hD]
    exact (hz u hu).emits D hD i y f hj

theorem regular [SlotFacts] (p : Nat.Primes) (hp : 2 < p.val)
    (S : ∀ v ∈ K.seg p, Stencil P.full (a v))
    (hs : ∀ v hv, P.Displays b (S v hv))
    (hg : ∀ g ∈ goals C s a, ∃ r ∈ g, r.Weak b (K.seg p)) :
    ∀ r ∈ targets C s a, ∃ x, r.Answer b (K.inner p) x := by
  rintro _ ⟨T,N,hN,rfl⟩
  obtain ⟨_,⟨W,hW,rfl⟩,hw⟩ := hg _
    ⟨T,max N.w (T.B.h * Real.log p.val),rfl⟩
  obtain ⟨hNW,hWa⟩ := max_le_iff.mp hW
  have hne : (K.seg p).Nonempty := by
    obtain ⟨v,hv⟩ := Width.exists_two K
    exact ⟨v,(hv.trans_lt hp).le⟩
  have ha (v : K.Pl) (hv : v ∈ K.seg p) : T.B.h * Real.log v.1.val ≤ W.w :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log
      (Nat.cast_pos.mpr v.1.property.pos) (Nat.cast_le.mpr hv)) T.B.pos.le) hWa
  obtain ⟨y,hly,hcy,hy⟩ := (P.answer_iff T W C _ S hs).mp
    (P.weak_answer T W _ hne S hs ha hw)
  exact (P.answer_iff T N C _ (fun v hv ↦ S v (Nat.le_of_lt hv))
    (fun v _ ↦ hs v _)).mpr
      (Width.narrow C a hp S hNW hN.le hWa y hly hcy hy)

end OAI.NumberTheory.BSD.C02.Incarnation

end
end

/-!
# Realization of stencils

An accurate picture of the model already gives a realization as emitters.
By the isometry argument of `ModelMetric`, this recovers lengths and lattice
operations. Then realization also commutes with digit matrix preimage:
shears give an inequality; for a retraction, lengths force equality; for
a section, use subtraction.
-/

namespace OAI.NumberTheory.BSD.C02.Incarnation

noncomputable section

open HeckeWeil.AR HeckeWeil.Ent

variable {s : Scale} {K : NF} {v : K.Pl}
variable {M : Sys s.ent K.wt} {a : ∀ w : K.Pl, Tower w}
variable {b : Pictures (diorama s a) M}

namespace Realize

variable {X Y : Coord s} {k : ℕ}

local notation "N" => Modulus.digit (Sigma.fst v) k

variable (h : (diorama s a v).Accurate (b v))
include h

private theorem emit_le {U V : (a v).Lat X k} (hle : U ≤ V) :
    Emit (b v (X,k) U) (Value.id _) (b v (X,k) V) := by
  refine h.shear ?_
  change (a v).Shear (i := (X,k)) (j := (X,k)) U V (Value.id (X.lab N))
  rw [← Tbl.dmap_ident]
  exact .mk _ (by rwa [V.comap_ident])

private theorem picture_anchor (X : Coord s) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    b v (X,k) ((a v).anchor X k d) = anchor d :=
  h.anchor (X,k) hd

private theorem emitter (U : (a v).Lat X k) : IsEmitter (b v (X,k) U) := by
  obtain ⟨d,hd,hl⟩ := U.exists_anchor
  refine ⟨emit_le h le_rfl, 0, d, ?_, ?_⟩
  · rw [Lower, ← picture_anchor h X k le_rfl]
    exact emit_le h (by rw [(a v).anchor_zero]; exact le_top)
  · rw [Upper, ← picture_anchor h X k hd]
    exact emit_le h hl

variable [ImageAPI]

private def showAs (U : (a v).Lat X k) : Em (M.L v) (X.lab N) := (emitter h U).em

private theorem iso : ModelMetric (showAs (X := X) (k := k) h) where
  rate := Em.rate_eq
  anc hd := Em.ext (by rw [Em.val_anchor]; exact picture_anchor h X k hd)
  dsq U V := by rw [← Em.dist_val]; exact h.dist_sq (i := (X,k)) U V
  anti := fun _ _ he ↦ (Em.emit_iff ..).mp (emit_le h he)

private theorem low (U : (a v).Lat X k) : anchor 0 ≤ showAs h U := by
  rw [anchor_zero, ← (iso (X := X) (k := k) h).map_top]
  exact (iso h).anti le_top

variable [M.FullEA]

private theorem pull_le (f : Tbl X Y ℤ) (U : (a v).Lat X k) :
    pull 0 (f.dmap N) (showAs h U) ≤ showAs h (U.comap f) :=
  ((f.quasi_dmap _).pull_le_iff (low h _) _).mpr
    (h.shear (i := (Y,k)) (j := (X,k)) (.mk f le_rfl))

private theorem undo {f : Tbl X Y ℤ} {g : Tbl Y X ℤ} (hfg : f.mul g = Tbl.ident X ℤ)
    (U : (a v).Lat X k) :
    pull 0 (g.dmap N) (pull 0 (f.dmap N) (showAs h U)) = showAs h U := by
  rw [(g.quasi_dmap _).pull_pull (f.quasi_dmap _), ← Tbl.dmap_mul, hfg,
    Tbl.dmap_ident, pull_id, sup_eq_left.mpr (low h _)]

variable [LatFacts]

private theorem retraction {f : Tbl X Y ℤ} {g : Tbl Y X ℤ} (hfg : f.mul g = Tbl.ident X ℤ)
    (U : (a v).Lat X k) :
    pull 0 (f.dmap N) (showAs h U) = showAs h (U.comap f) := by
  have l := (f.quasi_dmap N).pull_lower 0 (showAs h U)
  rw [anchor_zero] at l
  have e := (g.quasi_dmap N).len_pull_zero l
  rw [undo h hfg, (iso h).len_eq] at e
  have c := U.col_comap_le f
  rw [← (iso h).len_eq (U.comap f)] at c
  exact eq_of_len_eq (pull_le h f U)
    (le_antisymm (len_mono (pull_le h f U)) (c.trans e))

private theorem insertion {f : Tbl X Y ℤ} {g : Tbl Y X ℤ} (hfg : f.mul g = Tbl.ident X ℤ)
    (U : (a v).Lat Y k) :
    pull 0 (g.dmap N) (showAs h U) = showAs h (U.comap g) := by
  -- In emitter orientation, g is an outgoing projection and f its section.
  refine le_antisymm (pull_le h g U) ?_
  let d := Tbl.ident Y ℤ - g.mul f
  have sub : showAs h ((U.comap g).comap f) ≤ showAs h U ⊔ showAs h (U.comap d) := by
    rw [← (iso h).map_inf]
    have hs := U.comap_sub (Tbl.ident Y ℤ) (Tbl.ident Y ℤ - g.mul f)
    rw [sub_sub_cancel, U.comap_mul, U.comap_ident] at hs
    exact (iso h).anti hs
  have dg : Tbl.mul d g = 0 := by
    rw [Tbl.sub_mul, Tbl.mul_assoc, hfg, Tbl.mul_ident, Tbl.ident_mul, sub_self]
  have kill := pull_le h g (U.comap d)
  rw [← U.comap_mul, dg, U.comap_zero, (iso h).map_top, ← anchor_zero] at kill
  have q := g.quasi_dmap N
  have map := q.pull_mono 0 ((pull_le h f (U.comap g)).trans sub)
  rw [undo h hfg, q.pull_sup, sup_eq_left.mpr (kill.trans (q.pull_lower ..))] at map
  exact map

private theorem pull_eq (f : Tbl X Y ℤ) (U : (a v).Lat X k) :
    pull 0 (f.dmap N) (showAs h U) = showAs h (U.comap f) := by
  rw [← Tbl.fromCols_mul_snd (Tbl.ident X ℤ) f, Tbl.dmap_mul,
    (Tbl.quasi_dmap ..).pull_comp (Tbl.quasi_dmap ..), U.comap_mul,
    retraction h (Tbl.fromCols_mul_fst (Tbl.ident X ℤ) f), insertion h (Tbl.inr_mul_snd X Y ℤ)]

end Realize

variable [SysAPI] [ImageAPI] [M.FullEA] [LatFacts]

open Realize in
public theorem exists_stencil (P : Incarnation M)
    (h : (diorama s a v).Accurate (b v)) :
    ∃ S : Stencil P.full (a v), P.Displays b S := by
  choose cut hc using fun (D : ℝ) (X : Coord s) (k : ℕ) (U : (a v).Lat X k) =>
    P.exists_loc D (showAs h U ⊓ anchor (max D 0))
      ⟨le_inf (low h U) (anchor_mono (le_max_right ..)), inf_le_right⟩
  refine ⟨{
      display := showAs h
      cut := fun D {X k} => cut D X k
      display_anchor := fun _ _ {_} hh => (iso h).anc hh
      display_shift := fun {_ _} U {_} hh => (iso h).shift_eq U hh
      display_inf := fun U V => (iso h).map_inf U V
      display_sup := fun U V => (iso h).map_sup U V
      len_display := fun U => (iso h).len_eq U
      loc_cut_eq := fun D {_ _} U => hc D _ _ U
      map_cut := ?_
    }, fun _ => rfl⟩
  intro X Y k D hD f U hu
  have lc {Z : Coord s} (V : (a v).Lat Z k) (hv : (a v).anchor Z k D ≤ V) :
      P.loc (cut D Z k V) = showAs h V := by
    rw [hc, max_eq_left hD, ← (iso (X := Z) (k := k) h).anc hD]
    exact inf_eq_left.mpr ((iso h).anti hv)
  have hm := P.loc_map (f.quasi_dmap _) (cut D X k U)
  rw [lc _ hu, pull_eq, ← lc _ (U.anchor_le_comap hu f)] at hm
  exact le_antisymm (P.loc_le_loc.mp hm.le) (P.loc_le_loc.mp hm.ge)

end
end OAI.NumberTheory.BSD.C02.Incarnation
