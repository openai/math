module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Pilot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Telescope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellStamp

/-!
# Adding up finite-prime tests

Application of precision CRT. Then removal of the finite part of the
separating fee.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped Cut

/-! ## Pennies -/

namespace Money

variable {α : Type} {u : α → ℝ} (z : Money u)

private def rank : Coin → ℕ
  | .finite p => p.val
  | .infinite _ => 0

private lemma rank_le (v : Coin) : (rank v : ℝ) ≤ v.size := by
  cases v
  · exact le_rfl
  · simp [rank]

private def steps (i : α) : ℕ := ⌈|z.zone.choose i|⌉₊ + 1

private lemma steps_mod : Moderate u (fun i => z.steps i) :=
  ((z.zone.choose_spec.1.abs.add (.const _ 2)).of_le' (fun i => by
    rw [abs_of_nonneg (by positivity),steps,Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (abs_nonneg (z.zone.choose i))])).moderate

private lemma bounded {i v} (e : z.fee i v ≠ 0) : rank v < z.steps i := by
  have h := (rank_le v).trans ((z.zone.choose_spec.2 i v e).trans (le_abs_self _))
  apply Nat.lt_succ_of_le
  exact_mod_cast h.trans (Nat.le_ceil _)

private def L (a : Prefix z.steps) := z.mask (fun i v => rank v < (a i).val)
private def R (a : Prefix z.steps) := z.mask (fun i v => ¬rank v < (a i).val)
private def lot (k : Steps z.steps) := z.mask fun i v => rank v = (k i).val

private lemma loc (a b) (i) (e : a i = b i) : (z.L a).cut.val i = (z.L b).cut.val i := by
  rw [Money.cut_val,Money.cut_val]
  refine congrArg _ (Finsupp.ext fun _ => ?_)
  simp [L,e]

private lemma join (a) : z.L a + z.R a = z := mask_add ..

private lemma start : z.L 0 = 0 := by ext; simp [L]

private lemma finish : z.R (endP z.steps) = 0 := by
  ext i v
  rw [R, mask_fee, zero_fee]
  split
  · next h => exact not_ne_iff.mp fun e => h (z.bounded e)
  · rfl

private lemma separate (a) (i v) : (z.L a).fee i v = 0 ∨ (z.R a).fee i v = 0 := by
  rw [L, R, mask_fee, mask_fee]
  split_ifs <;> simp

private lemma step (k : Steps z.steps) :
    z.L k.stop = z.L k.start + z.lot k := by
  ext i v
  simp only [L, lot, Steps.start, Steps.stop, add_fee, mask_fee, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | ring

private lemma pinned (arch_zero : ∀ i, z.fee i arch = 0) (k : Steps z.steps) :
    ∃ q, (z.lot k).Pinned q := by
  let castPrime (n : ℕ) : Nat.Primes := if h : n.Prime then ⟨n,h⟩ else Classical.ofNonempty
  refine ⟨fun i => castPrime (k i).val, fun i v e => ?_⟩
  rw [lot, mask_fee] at e
  split at e
  · next he =>
      dsimp only
      rw [← he]
      cases v with
      | infinite w => exact (e (arch_zero _)).elim
      | finite p => simp [rank, castPrime, p.property, fin]
  · contradiction

end Money

section

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {X Y : Deck T C} {d : T} {p t k : Cut T}

private lemma append_zero (A B : T ⥤ C) (f : Sat A B d) :
    f.append (π B [0]) = 0 := by
  have h := killed B (ps:=[0]) List.mem_cons_self
  ext x y l
  rw [Sat.zero_app, ← Category.comp_id ((f.append _).app x y l), ← (QSlot B [0]).map_id,
    h.eq_zero _ (by simp), comp_zero]

private lemma append_of_dip {ps : List (Cut T)} (f : Sat (X.slot ps) (Y.slot ps) d)
    (hp : p ∈ ps) (l : Press ps [p,k]) (h : dip l f = 0) :
    f.append (π (Y.slot ps) [k]) = 0 := by
  ext x y e
  have hz : Kills (Y.slot ps) [p,k] ((π (Y.slot ps) [k]).app y) := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [Y.killed hp, zero_comp]
    · exact π_kills _ _ _ q hq
  obtain ⟨b,hb⟩ := (Y.quot l y).factors _ hz
  rw [Sat.append_app, ← hb, ← dip_app_assoc, h, Sat.zero_app, zero_comp, comp_zero, Sat.zero_app]

private lemma append_dip (f : Sat (X.slot [p]) (Y.slot [p]) d)
    (lt : k ≤ t) (h : dip .head (qs:=[p,k]) f = 0) :
    (dip .head f).append (π (Y.slot [p,t]) [k]) = 0 := by
  have l : Press [p,t] [p,k] := by
    intro q hq
    rw [List.mem_cons,List.mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact ⟨_,List.mem_cons_self,le_rfl⟩
    · exact ⟨_,by simp,lt⟩
  exact append_of_dip _ List.mem_cons_self l (by rw [dip_dip]; exact h)

end

/-! ## CRT in slot language -/

variable {C : Context} {W : WX C}
  {x y : W.α → Wrd W.I} {N : W.α → ℝ}

private abbrev OK (x : W.α → Wrd W.I) (ps) :=
  (⟨x,ps⟩ : W.Tray).BlankG (.rat _)

private lemma crt_slot (light : W.b.Light)
    {n : W.α → ℕ} (mod : Moderate W.b.u (fun i => n i)) (pos : ∀ i, 0 < n i)
    {ps} (hx : OK x ps) (hy : OK y ps) {t} (mem : t ∈ ps)
    (L R : Prefix n → Cut W.T)
    (add : ∀ a, L a + R a = t)
    (start : L 0 = 0) (last : R (endP n) = 0)
    (localL : ∀ a b i, a i = b i →
      (W.spotStep i).tm.cut (L a) = (W.spotStep i).tm.cut (L b))
    (sq : ∀ a, CartSq ((sky W y).slot ps) (L a) (R a))
    {d} (f : Oar N x y ps d)
    (step : ∀ j : Steps n, ∃ k, L j.stop = L j.start + k ∧
      f.append (π ((sea W N y).slot ps) [k]) = 0) : f = 0 :=
  crt light mod pos hx.pmArch _ hy.pmArch hy.valid ((sky W y).killed mem) L R add last
    localL sq f (by rw [start]; exact append_zero ..) step

namespace Lane

variable {ι : Type} [Fintype ι] (m : Lane W) (h : Pattern W.b.u ι)
  (hx : W.Valid x) (hy : W.Valid y)

variable (z : Money W.b.u) {t : Cut W.T}

private lemma loc (a b : Prefix z.steps) (i) (e : a i = b i) :
    (W.spotStep i).tm.cut (pay m.x (z.L a)) = (W.spotStep i).tm.cut (pay m.x (z.L b)) := by
  change (W.spotStep i).tm.cut (LegTwist.pinCut m.x (z.L a).cut) =
    (W.spotStep i).tm.cut (LegTwist.pinCut m.x (z.L b).cut)
  rw [WX.Step.tm_pinCut, WX.Step.tm_pinCut]
  exact congrArg _ (Subtype.ext (Ctrl.ext (funext fun _ => z.loc a b i e)))

include hx hy in
private lemma add_tests {d} (f : Oar N x y [(m.panel h).page] d)
    (arch_zero : ∀ i, z.fee i arch = 0) (ht : t = pay m.x z)
    (test : ∀ k a q, k = pay m.x a → a.Pinned q → k ≤ t →
      dip .head (qs:=[(m.panel h).page,k]) f = 0) :
    dip .head (qs:=[(m.panel h).page,t]) f = 0 := by
  refine crt_slot m.light z.steps_mod (fun _ => Nat.succ_pos _)
    (m.pin_blank h hx ht _) (m.pin_blank h hy ht _) (t:=t) (by simp)
    (fun a => pay m.x (z.L a)) (fun a => pay m.x (z.R a))
    (fun a => by rw [← map_add, z.join, ← ht]) (by rw [z.start,_root_.map_zero])
    (by rw [z.finish,_root_.map_zero]) (m.loc z) (fun a => m.pin_cart h hy ht (z.separate a)) _ ?_
  intro j
  obtain ⟨q,hq⟩ := z.pinned arch_zero j
  have e : z.L j.start + z.lot j + z.R j.stop = z := by rw [← z.step, z.join]
  have l : pay m.x (z.lot j) ≤ t := by
    have a := congrArg (pay m.x) e
    rw [map_add, map_add, ← ht] at a
    rw [← a]; exact le_add_self.trans le_self_add
  exact ⟨_, by rw [z.step,map_add], append_dip f l (test _ _ q rfl hq l)⟩

end Lane

/-! ## Assembly rebate -/

section
variable {ι T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* D] [Abelian D] {X Y : Deck T D} {d : T}
  [Fintype ι] {P : Panel ι T}

private lemma rebate (S : P.Split Y)
    (v : ∀ j, Sat (X.slot [P.leaf j]) (Y.slot [P.leaf j]) d)
    {t : Cut T} (a : Cut T) (sum : P.fee = a + t)
    (reg : Reg (Y.slot [P.page]) t) (r : ∀ j, Reg (Y.slot [P.leaf j]) t)
    (zero : dip .head (qs:=[P.page,t]) (S.assemble v) = 0) :
    ∃ f : Sat (X.slot [P.page]) (Y.slot [P.page]) (d + a),
      ∀ j, dip (P.read j) f = (v j).relax (le_add_of_nonneg_right a.2) := by
  have z : (S.assemble v).qslot [t] = 0 :=
    (Sat.qslot_eq_zero_iff ..).mpr fun x y h => congrArg (fun b => b.app x y h)
      (append_of_dip _ List.mem_cons_self .head zero)
  let b := (S.assemble v).divide reg z
  have p : d + P.fee = d + a + t := by rw [sum,add_assoc]; rfl
  have l : d + a ≤ d + P.fee := by rw [p]; exact le_add_of_nonneg_right t.2
  refine ⟨b.relax (sub_le_iff_le_add.mpr p.le), fun j => (Sat.relax_injective (r j) l p.le) ?_⟩
  dsimp only [b]
  rw [← dip_relax, Sat.relax_relax, Sat.divide_relax, S.dip_assemble]
  rfl

end

namespace Lane

variable {ι : Type} [Fintype ι] (m : Lane W) (h : Pattern W.b.u ι) {w : W.α → Wrd W.I}

public theorem square_up
    (hv : W.Valid w) (t : ι → Bool) (z : ι → Cut W.P)
    (tickets : ∀ j, m.Ticket h.a h.b (h.p j) (t j) (z j) (m.rate h).val)
    (g : ∀ j, Oar h.N (m.port h w) (m.port h w) [(m.panel h).leaf j] (m.rate h).val)
    (hg : ∀ j, m.Engine h j (g j)) :
    ∃ f : Oar h.N (m.cargo h w) (m.port h w) [(m.panel h).page]
      ((m.rate h).val + (m.rate h).val + (m.toll h).val),
      ∀ j, dip ((m.panel h).read j) f =
        ((m.haul h w t z j).comp (g j)).relax (le_add_of_nonneg_right (m.toll h).2) := by
  have hx : W.Valid (m.cargo h w) := valid_pack m.light _ h.ha hv
  have hy : W.Valid (m.port h w) := valid_pack m.light _ h.hb hv
  let S : (m.panel h).Split (sea W h.N (m.port h w)) :=
    ((m.split h hy (.rat _)).some.push _).push _
  have e : (m.panel h).fee = m.toll h + pay m.x (Fintype.card ι • h.tail) := m.bill_eq h
  refine rebate S (fun j => (m.haul h w t z j).comp (g j)) _ e
    (m.reg_coin h.short_total hy _ _) (fun j => m.reg_coin (h.short j) hy _ _)
    (m.add_tests h hx hy _ _ (fun i => by rw [Money.smul_fee,h.tail_arch,mul_zero]) rfl ?_)
  intro k a q hk pin le
  exact m.test_pin h w t z hv tickets S g hg hk pin (le.trans (le_add_self.trans e.ge))

open LegTwist in
public theorem patched
    (hw : W.Valid w) (z ζ : Cut W.P)
    (hx : ∀ i, h.price i • Pole.H ≤ z.val i)
    (hy : ∀ i, h.ε • Pole.H ≤ ζ.val i) :
    ∃ f : Oar h.N (pack m.x h.a w) (pack m.y h.b w)
        [m.e h.total] (pinCut m.x z + pinCut m.y ζ : Cut W.T).val,
      ∀ j, m.Spliced (dip (m.thinTo (h.le_total j)) f) := by
  choose t v tickets using m.exists_ticket h
  choose g hg using m.motor h (show W.Valid (m.port h w) from valid_pack m.light _ h.hb hw)
  obtain ⟨f,hf⟩ := m.square_up h hw t v tickets g hg
  have l : (m.rate h).val + (m.rate h).val + (m.toll h).val ≤ _ :=
    m.payment h z ζ hx hy
  refine ⟨f.relax l, fun j => ⟨m.rate h,m.rate h,t j,v j,tickets j,g j,hg j,?_⟩⟩
  refine ⟨le_rfl, (le_add_of_nonneg_right (m.toll h).2).trans l, ?_⟩
  change (dip ((m.panel h).read j) (f.relax l)).relax _ = _
  rw [dip_relax, hf]
  rfl

end Lane
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
