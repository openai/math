module
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
public import OAI.NumberTheory.BSD.RADCOM.C07.D.RigTasks
import OAI.NumberTheory.BSD.RADCOM.C07.D.Fold
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Permanent cell finite-batch realization

Starting at any epoch and any additional active trials away from future axes,
unfreeze through any finite prefix of permanent trials. The folding isos
carry the active trial wins at each step, by finite engine naturality.
Thus the permanent cells meet the engine hypothesis for validity of
moments, pricing, and specialization.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig

open Sheet Arr Ob HMat

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)
variable {D : Finset Draw} {t : Draw} {j : ℕ} {A : HMat ℕ}

/-! ## External tensors -/

lemma gext_empty : r.o.gext ∅ = 1 := by
  rw [Engine.gext, r.furnished.empty, Map.ob_one]

lemma gext_insert (hc : Compatible D)
    (hd : ∀ u ∈ D, Disjoint t.supp u.supp) :
    r.o.gext (insert t D) = r.o.gx t * r.o.gext D := by
  rw [Engine.gext, r.furnished.insert hc hd, W.η.ob_mulT]

lemma gx_comm {t' : Draw} (hd : Disjoint t.supp t'.supp) :
    r.o.gx t * r.o.gx t' = r.o.gx t' * r.o.gx t :=
  calc
    _ = r.o.gext {t,t'} := (r.gext_insert .singleton (by simpa)).symm
    _ = r.o.gext {t',t} := by rw [Finset.pair_comm]
    _ = _ := r.gext_insert .singleton (by simpa using hd.symm)

lemma gext_peel (hc : Compatible D) (ht : t ∈ D) :
    r.o.gext D = r.o.gx t * r.o.gext (D.erase t) :=
  (congrArg r.o.gext (Finset.insert_erase ht).symm).trans
    (r.gext_insert (hc.subset (Finset.erase_subset ..)) (by
      intro u hu
      exact hc ht (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1.symm))

/-! ## Single active win -/

variable {C : Sheet}

/-- Equality from carrying both ways. -/
lemma carry_both [C.Tensor] [C.Rectangle] {f : C.Arr} {Y : C.Ob} {u v : C.Cut}
    (i : f.Iso) (hv : v ≤ (f.tgt * Y).full)
    (le : (f * Y.id).map u ≤ v) (ge : (f.inv * Y.id).map v ≤ u) :
    (f * Y.id).map u = v := by
  refine le_antisymm le (?_ : v ≤ _)
  have h := (f * Y.id).map_mono ge
  rwₒ [← map_comp, ← comp_mul_id, i.comp_inv, ← id_mul, map_id, inf_eq_left.mpr hv] at h
  exact h

lemma inverse_carry {f : C.Arr} (i : f.Iso) {u v : C.Cut} (e : f.map u = v) :
    f.inv.map v ≤ u := by
  rw [← e, ← map_comp, i.inv_comp, map_id]
  exact inf_le_left

variable (B : Box) (w : ℝ)

lemma fold_active (ht : t.At (r.y j) A)
    (hd : Disjoint (r.draw j).supp t.supp) (e l i s) :
    (r.gfold j A B w * (r.o.gx t).id).map
      (r.o.win (r.step j A B w) t e l i s * (r.gx j).full) =
        r.o.win (r.arena j A B w) t e l i s := by
  have ha := ht.dp
  have h : (r.arena j A B w).Game (Armed r.K) t := ⟨r.armed j, ht⟩
  have h' : (r.step j A B w).Game (Armed r.K) t :=
    ⟨r.armed _, r.grow_at ht hd⟩
  have f := r.gfold_on ha B w
  have i₀ := r.gfold_iso ha B w
  by_cases hl : t.w.Legal B e l
  case neg =>
    rw [r.furnished.illegal h hl, r.furnished.illegal h' hl]
    rw [← full_mul, mul_assoc, r.gx_comm hd.symm, ← mul_assoc, ← f.src, ← f.tgt]
    have epi := (i₀.mul (show (r.o.gx t).id.Iso by wt)).epi
    simpa only [im, src_mul, src_id, tgt_mul, tgt_id] using epi.im
  have hs : t.Shift B B e e l 0 := ⟨le_rfl, by simp, by simp, hl, hl⟩
  have hu : r.gx j = 1 ∨ ∃ d, r.gx j = r.o.gx d ∧ Disjoint t.supp d.supp :=
    .inr ⟨r.draw j, rfl, hd.symm⟩
  have hp z b :
      (r.gfold j A B w).map ((r.step j A B w).packet t z b * (r.gx j).full) =
        (r.arena j A B w).packet t z b :=
    r.gfold_packet ha ht.y ..
  have harp := r.rise_dp ht
  have f' : r.gfold j (A + t.rise) B w :ₒ
      W.η.ob ((r.step j A B w).raised t) * r.gx j ⟶
      W.η.ob ((r.arena j A B w).raised t) := by
    have g := r.gfold_on harp B w
    rw [step, r.grow_add] at g
    exact g
  have cs (a) (hh : a ∈ T.H t.rise) :
      Conj (r.gfold j A B w) (r.gfold j (A+t.rise) B w)
        (W.η.arr ((r.step j A B w).marker t a) * (r.gx j).id)
        (W.η.arr ((r.arena j A B w).marker t a)) := by
    have eq := r.gfold_mark ha harp (s := a) (by simpa) B w
    have g := r.gfold_on harp B w
    have k := r.gmark_on (r.dp_grow ha) (r.dp_grow harp) B w a
    have k₀ := r.gmark_on ha harp B w a
    have c := Conj.of_eq eq (by wt) (by wt) i₀ (r.gfold_iso harp B w)
    rw [r.grow_add] at c
    exact c
  refine carry_both i₀ ?_ ?_ ?_
  · rw [f.tgt]
    exact r.furnished.le h ..
  · have carry := r.furnished.carries_more (f := r.gfold j A B w)
      (f' := r.gfold j (A+t.rise) B w) h' h hs hu (.inl rfl)
    simp only [full_one, id_one, mul_one, add_zero, Box.box_h] at carry
    exact carry f (fun z b => (hp z b).le)
      (fun b _ => (r.gfold_clk ha ..).le) f' (fun a hh => (cs a hh).eq) i s
  · have carry := r.furnished.carries_more (f := (r.gfold j A B w).inv)
      (f' := (r.gfold j (A+t.rise) B w).inv) h h' hs (.inl rfl) hu
    simp only [full_one, id_one, mul_one, add_zero, Box.box_h] at carry
    exact carry (by wt) (fun z b => inverse_carry i₀ (hp z b))
      (fun b _ => inverse_carry i₀ (r.gfold_clk ha ..))
      (by wt) (fun a hh => (cs a hh).symm.eq) i s

/-! ## Unfreezing an active batch -/

structure Active (j) (A) (D : Finset Draw) : Prop extends Plays D (r.y j) A where
  clear {k} : j ≤ k → ∀ t ∈ D, Disjoint (r.draw k).supp t.supp

variable {r}

lemma Active.new (h : r.Active j A D) : r.draw j ∉ D :=
  fun hf => Finset.disjoint_left.mp (h.clear le_rfl _ hf) (r.draw j).y_supp (r.draw j).y_supp

lemma Active.step (h : r.Active j A D) :
    r.Active (j+1) (r.grow j A) (insert (r.draw j) D) where
  compatible := h.compatible.insert (h.clear le_rfl)
  dp := r.dp_grow h.dp
  each := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact r.draw_at h.dp
    · exact r.grow_at (h.each ht) (h.clear le_rfl _ ht)
  clear := by
    intro k hk t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact r.run.pair (show j < k from hk).ne'
    · exact h.clear (by omega) t ht

lemma Active.bump (h : r.Active j A D) :
    r.o.gext (insert (r.draw j) D) = r.gx j * r.o.gext D :=
  r.gext_insert h.compatible (h.clear le_rfl)

lemma Active.mult (h : r.Active j A D) :
    r.o.mult (r.step j A B w) (insert (r.draw j) D) =
      r.o.mult (r.arena j A B w) D := by
  unfold Engine.mult
  rw [r.furnished.insert h.compatible (h.clear le_rfl), W.r_mul, ← mul_assoc, r.furnished.rank]
  congr 1
  change ((r.q (j+1)).rf (r.grow j A)).ρ * _ = ((r.q j).rf A).ρ
  rw [r.rho (r.dp_grow h.dp), r.rho h.dp, r.insert_axis,
    Finset.prod_insert (r.y_fresh j), (r.draw_at h.dp).coord,
    Finset.prod_congr rfl (fun _ hi => r.diagonal_grow hi A),
    mul_right_comm, one_div, mul_inv_cancel₀ (Rat.cast_pos.mpr (r.draw j).w.a_pos).ne', one_mul]

lemma Active.wins (h : r.Active j A D) (ht : t ∈ D) (e l i s) :
    (r.gfold j A B w * (r.o.gext D).id).map
      (r.o.wins (r.step j A B w) (insert (r.draw j) D) t e l i s) =
        r.o.wins (r.arena j A B w) D t e l i s := by
  have hd := h.clear le_rfl t ht
  have hn : r.draw j ≠ t := by rintro rfl; exact h.new ht
  unfold Engine.wins
  rw [r.gext_peel h.compatible ht, id_mul, ← mul_assoc,
    Finset.erase_insert_of_ne hn,
    r.gext_insert (h.compatible.subset (Finset.erase_subset ..))
      (fun _ hu => h.clear le_rfl _ (Finset.mem_of_mem_erase hu)),
    full_mul, ← mul_assoc, map_mul_id _ le_rfl,
    r.fold_active B w (h.each ht) hd]
  have h' : (r.step j A B w).Game (Armed r.K) t :=
    ⟨r.armed _, r.grow_at (h.each ht) hd⟩
  rw [src_mul, src_id, (r.gfold_on h.dp ..).src, mul_assoc,
    r.gx_comm hd, ← mul_assoc, full_mul]
  exact mul_le_mul' (r.furnished.le h' ..) le_rfl

lemma Active.zero (h : r.Active j A D) (e l i s) :
    (r.gfold j A B w * (r.o.gext D).id).map
      (r.o.wins (r.step j A B w) (insert (r.draw j) D) (r.draw j) e l i s) =
        (r.cell j A B w).win ⟨0,e,l⟩ i s * (r.o.gext D).full := by
  rw [Engine.wins, Finset.erase_insert h.new, map_mul_id _ le_rfl]
  · rfl
  rw [(r.gfold_on h.dp ..).src]
  exact r.furnished.le (r.game h.dp ..) ..

lemma Active.clk (h : r.Active j A D) (b) :
    (r.gfold j A B w * (r.o.gext D).id).map
      (r.o.clock (r.step j A B w) (insert (r.draw j) D) b) =
        r.o.clock (r.arena j A B w) D b := by
  rw [Engine.clock, h.bump, full_mul, ← mul_assoc, map_mul_id _ le_rfl, r.gfold_clk h.dp]
  · rfl
  rw [(r.gfold_on h.dp ..).src, full_mul]
  refine mul_le_mul' ?_ le_rfl
  have hon : W.η.arr ((r.step j A B w).res b) :ₒ
      (r.step j A B w).gslot ⟶ (r.step j A b w).gslot :=
    W.η.arr_on ((r.rf_full ..).valid.res ..)
  conv_rhs => rw [← hon.src]
  exact ker_le_full _

lemma cell_le (ha : A.DP (r.y j)) (n e l i s) :
    (r.cell j A B w).win ⟨n,e,l⟩ i s ≤ (r.arena j A B w).gslot.full := by
  rw [← (r.gfold_on ha ..).tgt]
  cases n with
  | zero => rw [win_zero]; exact map_le_full ..
  | succ n => rw [win_succ]; exact map_le_full ..

lemma Active.succ (h : r.Active j A D) (n e l i s) :
    (r.gfold j A B w * (r.o.gext D).id).map
      ((r.cell (j+1) (r.grow j A) B w).win ⟨n,e,l⟩ i s *
        (r.o.gext (insert (r.draw j) D)).full) =
        (r.cell j A B w).win ⟨n+1,e,l⟩ i s * (r.o.gext D).full := by
  rw [h.bump, full_mul, ← mul_assoc, map_mul_id _ le_rfl]
  · rfl
  rw [(r.gfold_on h.dp ..).src, full_mul]
  exact mul_le_mul' (cell_le B w (r.dp_grow h.dp) ..) le_rfl

/-! ## Through finite prefixes -/

variable (r) in
structure PlaysBack (j A B w D) (n : ℕ) (L : Arena T W P) (S : Finset Draw)
    (f : W.C.Arr) : Prop where
  box : L.B = B
  width : L.w = w
  ready : Armed r.K L.v
  plays : Plays S L.v.y L.A
  mult : r.o.mult L S = r.o.mult (r.arena j A B w) D
  active : D ⊆ S
  mem (k) : k < n → r.draw (j+k) ∈ S
  on : f :ₒ r.o.host L S ⟶ r.o.host (r.arena j A B w) D
  iso : f.Iso
  clk (b) : (W.η.arr f).map (r.o.clock L S b) = r.o.clock (r.arena j A B w) D b
  wins : ∀ t ∈ D, ∀ e l i s, (W.η.arr f).map (r.o.wins L S t e l i s) =
    r.o.wins (r.arena j A B w) D t e l i s
  cell (k) : k < n → ∀ e l i s, (W.η.arr f).map (r.o.wins L S (r.draw (j+k)) e l i s) =
    (r.cell j A B w).win ⟨k,e,l⟩ i s * (r.o.gext D).full

lemma Active.refl (h : r.Active j A D) :
    r.PlaysBack j A B w D 0 (r.arena j A B w) D (r.o.host (r.arena j A B w) D).id where
  box := rfl
  width := rfl
  ready := r.armed _
  plays := h.toPlays
  mult := rfl
  active := le_rfl
  mem _ h := (Nat.not_lt_zero _ h).elim
  on := by wt
  iso := by wt
  clk b := by
    rw [Map.arr_idT, map_id, inf_eq_left, Engine.host, Map.ob_mulT, full_mul]
    refine mul_le_mul' ?_ le_rfl
    have hon : W.η.arr ((r.arena j A B w).res b) :ₒ
        (r.arena j A B w).gslot ⟶ (r.arena j A b w).gslot :=
      W.η.arr_on ((r.rf_full ..).valid.res ..)
    change _ ≤ (r.arena j A B w).gslot.full
    conv_rhs => rw [← hon.src]
    exact ker_le_full _
  wins := by
    intro t ht e l i s
    rw [Map.arr_idT, map_id, inf_eq_left, Engine.host, Map.ob_mulT]
    change _ ≤ (_ * r.o.gext D).full
    rw [r.gext_peel h.compatible ht, ← mul_assoc, full_mul]
    have ht' : (r.arena j A B w).Game (Armed r.K) t := ⟨r.armed _, h.each ht⟩
    exact mul_le_mul' (r.furnished.le ht' ..) le_rfl
  cell _ h := (Nat.not_lt_zero _ h).elim

lemma Active.playsBack (h : r.Active j A D) (n) :
    ∃ L S f, r.PlaysBack j A B w D n L S f := by
  induction n generalizing j A D with
  | zero => exact ⟨_, _, _, h.refl B w⟩
  | succ n ih =>
    obtain ⟨L, S, f, p⟩ := ih h.step
    let g := r.fold j A (.slot B w) * (r.o.ext D).id
    have hg : g :ₒ
        r.o.host (r.arena (j+1) (r.grow j A) B w) (insert (r.draw j) D) ⟶
        r.o.host (r.arena j A B w) D := by
      rw [Engine.host, r.furnished.insert h.compatible (h.clear le_rfl), ← mul_assoc]
      exact (r.fold_on h.dp B w).mul ⟨rfl,rfl⟩
    have hf := p.on
    have map (U) : (W.η.arr (g ⊚ f)).map U =
        (r.gfold j A B w * (r.o.gext D).id).map ((W.η.arr f).map U) := by
      rwₒ [Map.arr_compT, map_comp]
      unfold g
      rw [Map.arr_mulT, Map.arr_idT]
      rfl
    refine ⟨L, S, g ⊚ f, {
      box := p.box
      width := p.width
      ready := p.ready
      plays := p.plays
      mult := p.mult.trans (h.mult B w)
      active := (Finset.subset_insert ..).trans p.active
      mem := ?_
      on := hg.comp hf
      iso := ((r.fold_iso h.dp _).mul (by wt)).comp p.iso (show f.tgt = g.src by wt)
      clk := ?_
      wins := ?_
      cell := ?_
    }⟩
    · rintro (_|k) hk
      · exact p.active (Finset.mem_insert_self ..)
      · rw [← Nat.succ_add_eq_add_succ]
        exact p.mem k (by omega)
    · intro b
      rw [map, p.clk]
      exact h.clk B w b
    · intro t ht e l i s
      rw [map, p.wins t (Finset.mem_insert_of_mem ht)]
      exact h.wins B w ht ..
    · rintro (_|k) hk e l i s
      · rw [map, Nat.add_zero, p.wins _ (Finset.mem_insert_self ..)]
        exact h.zero B w ..
      · rw [map, ← Nat.succ_add_eq_add_succ, p.cell k (by omega)]
        exact h.succ B w ..

/-! ## Built -/

lemma built_cell (ha : A.DP (r.y j)) :
    r.o.Built (Armed r.K) (r.cell j A B w) (r.arena j A B w).slot w where
  host := rfl
  repeat_width := r.repeat_width j
  realizes n _ := by
    have h : r.Active j A ∅ :=
      ⟨⟨.empty, ha, by simp⟩, by simp⟩
    obtain ⟨L,S,f,p⟩ := h.playsBack B w n
    refine ⟨L, S, fun k => r.draw (j+k), f, {
      ready := p.ready
      plays := p.plays
      box := p.box.symm
      width := p.width.symm
      mult := ?_
      on := ?_
      iso := p.iso
      mem := fun {k} => p.mem k
      inj := fun _ _ _ _ e => Nat.add_left_cancel (r.draw_injective e)
      widths := fun _ => rfl
      clk := ?_
      wins := ?_
    }⟩
    · rw [p.mult, Engine.mult, r.furnished.empty, W.r_one, mul_one]
      rfl
    · have a := p.on
      rw [Engine.host, Engine.host, r.furnished.empty, mul_one] at a
      exact a
    · intro b
      rw [p.clk, Engine.clock, r.gext_empty, full_one, mul_one]
      rfl
    · intro k hk i s
      rw [p.cell _ hk, r.gext_empty, full_one, mul_one]

open Filter

lemma built_extra (ht : r.Extra A t) :
    r.o.Built (Armed r.K) (r.extra A B w t) ((r.arena 0 A B w).slot * r.o.x t) w where
  host := by rw [Map.ob_mulT]; rfl
  repeat_width a := by
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨k,hk,e⟩ := frequently_atTop.mp (r.repeat_width 0 a) N
    exact ⟨k+1, by omega, e⟩
  realizes n _ := by
    have h : r.Active 0 A {t} :=
      ⟨.singleton ht.toAt, fun {_} _ => by simpa using ht.avoids _⟩
    have ne (k) : r.draw k ≠ t := by
      intro e
      have := ht.avoids k
      rw [e] at this
      exact Finset.disjoint_left.mp this t.y_supp t.y_supp
    obtain ⟨L,S,f,p⟩ := h.playsBack B w n
    refine ⟨L, S, fun k => k.casesOn t (fun i => r.draw (0+i)), f, {
      ready := p.ready
      plays := p.plays
      box := p.box.symm
      width := p.width.symm
      mult := p.mult.symm
      on := p.on
      iso := p.iso
      mem := ?_
      inj := ?_
      widths := ?_
      clk := p.clk
      wins := ?_
    }⟩
    · rintro (_|k) hk
      · exact p.active (Finset.mem_singleton_self t)
      · exact p.mem k (by omega)
    · rintro (_|k) _ (_|l) _ e
      · rfl
      · exact (ne _ e.symm).elim
      · exact (ne _ e).elim
      · exact congrArg Nat.succ (Nat.add_left_cancel (r.draw_injective e))
    · rintro (_|k) _ <;> rfl
    · rintro ⟨(_|k),e,l⟩ hk i s
      · have hw := p.wins t (Finset.mem_singleton_self _) e l i s
        rw [Engine.wins, Engine.wins, Finset.erase_singleton, r.gext_empty,
          full_one, mul_one] at hw
        exact hw
      · change k+1 < n at hk
        exact p.cell k (by omega) e l i s

public theorem builtThm : BuiltThm where
  built _ := {
    cell ha _ _ := built_cell _ _ ha
    extra ht _ _ := built_extra _ _ ht
  }

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
