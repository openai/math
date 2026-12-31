module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Memory
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Schedule

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

open Dial Function Exec

variable {X Y Z : Type}

/-! ## Scans -/

/-- A way to query data anywhere around a drum. Request and target
are fields in memory. Walking once around the drum, at each key:

* if the request is at first, modify the target according to that key's data,
* roll the request back one step.

So the request is restored, the correct answer applied. -/
theorem Drum.scan (a : Drum X) [DecidableEq X]
    {R : X → X × Y → X × Y → Prop} (f : X → Y → Y)
    (step : ∀ z m y, R z (m, y) (a.next.symm m, if m = a.first then f z y else y))
    (x : X) (y : Y) :
    Steps R a.wheel (x, y) (x, f x y) := by
  have aux (l : List X) (hl : l.Nodup) (i) (hi : i + l.length = a.wheel.length)
      (w : Steps (turn a.next) l ((a.next^[i]) a.first) a.first)
      (m : X) (hm : (a.next^[i]) m = x) (u : Y) :
      Steps R l (m, u) (x, if x ∈ l then f x u else u) := by
    induction l generalizing i m u with
    | nil =>
      rw [show i = a.wheel.length from hi, a.restores] at hm
      rw [hm, ite_eq_right List.not_mem_nil]
      exact Steps.nil _
    | cons z l ih =>
      obtain ⟨_, ⟨ez, rfl⟩, w⟩ := w
      obtain ⟨hz, hl⟩ := List.nodup_cons.mp hl
      rw [← iterate_succ_apply' a.next i] at w
      have hm' : (a.next^[i+1]) (a.next.symm m) = x := by
        rw [iterate_succ_apply, Equiv.apply_symm_apply, hm]
      have test : m = a.first ↔ x = z := by
        rw [ez, ← hm, (a.next.injective.iterate i).eq_iff]
      have next := ih hl _ (by rw [List.length_cons] at hi; omega) w _ hm'
      refine Steps.cons (step z m u) ?_
      by_cases e : x = z
      · rw [ite_eq_left (test.mpr e)]
        rw [← e] at hz ⊢
        simpa only [ite_eq_right hz, ite_eq_left (List.mem_cons_self ..)] using next (f x u)
      · rw [ite_eq_right (mt test.mp e)]
        simp only [List.mem_cons, e, false_or]
        exact next u
  have h := aux _ a.nodup 0 (Nat.zero_add _) a.cycle x rfl y
  rwa [ite_eq_left (a.full x)] at h

private lemma swap_on [DecidableEq X] [DecidableEq Y] (c x : X) (a b y : Y) :
    Equiv.swap (c, a) (c, b) (x, y) =
      (x, if x = c then Equiv.swap a b y else y) := by
  split
  · subst x
    by_cases e : y = a
    · rw [e, Equiv.swap_apply_left, Equiv.swap_apply_left]
    by_cases g : y = b
    · rw [g, Equiv.swap_apply_right, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne e g]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => e (congrArg Prod.snd h)) (fun h => g (congrArg Prod.snd h))
  · rename_i h
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => h (congrArg Prod.fst e)) (fun e => h (congrArg Prod.fst e))

variable {d : ℕ} {s : Stock d} {b : Bench s}

lemma Book.emit_cons {c : Codec s} (D : Book c) (F) (Fs) :
    D.emit (F :: Fs) = D.block F ++ D.emit Fs := rfl

namespace Live

variable (H : Live b)
include H

section

variable [DecidableEq Y] {m : Row s.n × Y × Z → s.Record}

private theorem query_row
    (hs : Sends (rowW ×ᵥ free ×ᵥ free) s.wires m) (hi : Injective m) (u v : Y) :
    Can b (cap s.n 2464) m (fun p =>
      m ((row s.n).next.symm p.1,
         if p.1 = (row s.n).first then Equiv.swap u v p.2.1 else p.2.1,
         p.2.2)) := by
  let a := row s.n
  let g (p : Row s.n × Y × Z) :=
    (p.1, if p.1 = a.first then Equiv.swap u v p.2.1 else p.2.1, p.2.2)
  have apply : Can b (resolution s.n) m (m ∘ g) := by
    let e := Equiv.prodAssoc (Row s.n) Y Z
    have he : Sends (free ×ᵥ free) (rowW ×ᵥ free ×ᵥ free) e :=
      Sends.via fun h => (h.fst.then_any Prod.fst).pair ((h.fst.then_any Prod.snd).pair h.snd)
    refine ((H.exchange (hs.comp he) (hi.comp e.injective)
      (a.first, u) (a.first, v)).pre e.symm).final fun p => ?_
    exact congrArg (fun q => m (e (q, p.2.2))) (swap_on ..)
  have hs' : Sends (rowW ×ᵥ free) s.wires m :=
    hs.comp (Sends.via fun h => h.fst.pair h.snd.loosen)
  have roll := Pulse.all H.pulse_row hs' hi true
  refine (apply.trans (roll.pre g)).mono ?_
  exact (((H.small le_rfl).add (H.budget 1205)).mono (by decide)).le

/-- One frame queries the book at requested row x; swaps target values to
apply answer. -/
theorem query (c : Codec s) (hs : Sends (rowW ×ᵥ free ×ᵥ free) s.wires m)
    (hi : Injective m) (base : Y) (value : Option s.Tok → Y) :
    ∃ F, ∀ D : Book c, Clean s (D.block F) ∧
      ∀ x y z, s.sealed (D.block F)
        (b.place (m (x, y, z)))
        (b.place (m (x, Equiv.swap base (value (D.read x)) y, z))) := by
  choose ts len clean run using
    fun d => H.can_exact (H.query_row hs hi base (value d))
  refine ⟨⟨ts, len⟩, fun D => ⟨?_, ?_⟩⟩
  · intro t ht
    obtain ⟨x, _, ht⟩ := List.mem_flatMap.mp ht
    exact clean (D.read x) t ht
  · intro x y z
    let a (p : Row s.n × Y) := b.place (m (p.1, p.2, z))
    let R i p q := s.sealed (ts (D.read i)) (a p) (a q)
    have steps := (row s.n).scan (R := R) (fun i => Equiv.swap base (value (D.read i)))
      (fun i r t => run (D.read i) (r, t, z)) x y
    exact steps.flatMap (f := a) (fun h => h)

end

private lemma scratch (c : Codec s) :
    ∃ F, ∀ D : Book c, Clean s (D.block F) ∧
      ∀ o z a r i u t, s.sealed (D.block F)
        (b.place (s.stash (label s.n (o, z, a), r, i, u, t)))
        (b.place (s.stash (label s.n (o, z, a), r, i, u, Equiv.swap 0 (c.enc (D.read z)) t))) := by
  -- Query by row z; target = scratch.
  let pack (x : Row s.n × Tag s.n × Low s.n × Page s.n × Reg s.n × s.cfg.Bin × Option s.Tok) :=
    let y := x.2.2
    (((x.1, y.2.1), y.1), y.2.2.1, y.2.2.2.1, y.2.2.2.2, x.2.1)
  have hs : Sends (rowW ×ᵥ free ×ᵥ free) s.wires (s.stash ∘ pack) :=
    s.stash_sends.comp (Sends.via fun h =>
      let y := h.snd.snd
      ((h.fst.pair (y.then_any (·.2.1))).pair (y.then_any (·.1))).pair <|
        (y.then_any (·.2.2.1)).pair <|
          (y.then_any (·.2.2.2.1)).pair <|
            (y.then_any (·.2.2.2.2)).pair h.snd.fst)
  have hi : Injective pack := LeftInverse.injective
    (g := fun x => (x.1.1.1, x.2.2.2.2, x.1.2, x.1.1.2, x.2.1, x.2.2.1, x.2.2.2.1))
    (fun _ => rfl)
  obtain ⟨F, h⟩ := H.query c hs (s.stash_inj.comp hi) 0 c.enc
  exact ⟨F, fun D => ⟨(h D).1, fun o z a r i u t =>
    (h D).2 z t ((o, a.2), a.1, r, i, u)⟩⟩

private lemma cache [DecidableEq (Option s.Tok)] (c : Codec s) :
    ∃ F, ∀ D : Book c, Clean s (D.block F) ∧
      ∀ o z a r i u t, s.sealed (D.block F)
        (b.place (s.stash (label s.n (o, z, a), r, i, u, t)))
        (b.place (s.stash (label s.n (o, z, a), r, i,
          Equiv.swap none (D.read (t, o, a)) u, t))) := by
  -- Query by (scratch, outer, column); target = cache.
  let pack (x : Row s.n × Option s.Tok × Row s.n × Reg s.n × s.cfg.Bin) :=
    (label s.n (x.1.2.1, x.2.2.1, x.1.2.2), x.2.2.2.1, x.2.2.2.2, x.2.1, x.1.1)
  have hs : Sends (rowW ×ᵥ free ×ᵥ free) s.wires (s.stash ∘ pack) :=
    s.stash_sends.comp (Sends.via fun h =>
      let v := h.fst.snd
      let y := h.snd.snd
      (((y.then_any (·.1)).pair v.snd.fst).pair (v.fst.pair v.snd.snd)).pair <|
        (y.then_any (·.2.1)).pair <|
          (y.then_any (·.2.2)).pair <| h.snd.fst.pair h.fst.fst)
  have hi : Injective pack := LeftInverse.injective
    (g := fun x => ((x.2.2.2.2, x.1.2.1, x.1.1.2, x.1.2.2), x.2.2.2.1, x.1.1.1, x.2.1, x.2.2.1))
    (fun _ => rfl)
  obtain ⟨F, h⟩ := H.query c hs (s.stash_inj.comp hi) none id
  exact ⟨F, fun D => ⟨(h D).1, fun o z a r i u t =>
    (h D).2 (t, o, a) u (z, r, i)⟩⟩

/-- Implement fetch (or unfetch) by three queries, restoring scratch. -/
theorem fetch (c : Codec s) (undo : Bool) :
    Built b c 3 [.seal (.fetch undo)] := by
  classical
  obtain ⟨F, hf⟩ := H.scratch c
  obtain ⟨G, hg⟩ := H.cache c
  refine Built.sealer (Fs := [F, G, F]) (Nat.succ_pos _) le_rfl (fun D => ?_)
  rw [D.emit_cons, D.emit_cons, D.emit_single]
  refine ⟨(hf D).1.append ((hg D).1.append (hf D).1), ?_⟩
  intro x y h
  cases h with
  | fetch _ p r i =>
    obtain ⟨⟨o, z, a⟩, rfl⟩ := (label s.n).surjective p
    let u (w : Bool) := if w then some (D.token (label s.n (o, z, a))) else none
    have eq : Equiv.swap none (D.read (c.enc (D.read z), o, a)) (u undo) = u (!undo) := by
      rw [D.lookup]
      cases undo
      · exact Equiv.swap_apply_left ..
      · exact Equiv.swap_apply_right ..
    have save := (hf D).2 o z a r i (u undo) 0
    have read := (hg D).2 o z a r i (u undo) (c.enc (D.read z))
    have restore := (hf D).2 o z a r i (u (!undo)) (c.enc (D.read z))
    rw [Equiv.swap_apply_left] at save
    rw [eq] at read
    rw [Equiv.swap_apply_right] at restore
    exact save.append (read.append restore)

/-! ## Non-excursion programming -/

theorem sealing (c : Codec s) (op : Sealer s.cfg) :
    Built b c 3 [.seal op] := by
  cases op with
  | fetch undo => exact H.fetch c undo
  | route σ =>
    obtain ⟨F, h⟩ := H.can_block c (H.route σ) (cap.mono _ (by decide))
    refine Built.sealer (Fs := [F]) (Nat.succ_pos _) (by simp) (fun D => ?_)
    rw [D.emit_single]
    refine ⟨(h D).1, fun x y hr => ?_⟩
    cases hr
    exact (h D).2 x
  | shift back keys =>
    obtain ⟨F, h⟩ := H.can_block c (H.shift back keys) (cap.mono _ (by decide))
    refine Built.sealer (Fs := [F]) (Nat.succ_pos _) (by simp) (fun D => ?_)
    rw [D.emit_single]
    refine ⟨(h D).1, fun x y hr => ?_⟩
    cases hr with
    | shift _ _ p u r i => exact (h D).2 (p, r, i, u, 0)

private theorem ticks_short (a : Call s.cfg) :
    (b.plan.stream a.ticks).length ≤ cap s.n 64 := by
  rw [TickPlan.stream, List.length_map]
  have hk : Budget s.n 48 a.ticks.length :=
    ⟨H.two, a.short.trans_eq (cap.pow _ _).symm⟩
  exact (length_flat_le H.plan.short _).trans (((hk.mul (H.small le_rfl)).mono (by decide)).le)

private theorem tick (a : Call s.cfg) {t} (ht : t ∈ b.plan.stream a.ticks) :
    s.internal t ∧ b.idles t := by
  obtain ⟨shot, h, rfl⟩ := List.mem_map.mp ht
  obtain ⟨t, _, hm⟩ := List.mem_flatMap.mp h
  exact H.shots t shot hm

/-- Call in three frames: staging, ticks, staging in reverse. -/
theorem call (c : Codec s) (a : Call s.cfg) :
    Built b c 3 [.call a] := by
  obtain ⟨F, deploy⟩ := H.can_block c (Stage.deploy a H) (cap.mono _ (by decide))
  have ht := H.ticks_short a
  obtain ⟨G, tickFrame⟩ := H.once c (ht.trans (cap.mono _ (by decide)))
  obtain ⟨K, recover⟩ := H.can_block c (Stage.recover a H) (cap.mono _ (by decide))
  refine Built.single (Fs := [F, G, K]) (Nat.succ_pos _) le_rfl (fun D => ?_)
  obtain ⟨pad, e, hp⟩ := tickFrame D
  rw [D.emit_cons, D.emit_cons, D.emit_single, e, List.append_assoc]
  have hc : Clean s (b.plan.stream a.ticks) := fun _ hm => (H.tick a hm).1
  refine ⟨(deploy D).1.append (hc.append (hp.clean.append (recover D).1)), ?_⟩
  intro p q hal sync
  have before := (deploy D).2
  have after (x) := (hp.stays _).append ((recover D).2 x)
  constructor
  · intro x hn
    have hw : s.work (Stage.stage a x) := by rw [Stage.skip a x hn]; exact s.work_cell x
    exact sync.sealed b <| (before x).append <|
      (Steps.stays (fun _ hm => (H.tick a hm).2 _ hw)).append (after x)
  · obtain ⟨i, left, more⟩ := sync.split
    obtain ⟨j, mid, right⟩ := more.split
    have hi : Aligned i := by rw [← left.time, D.length_block]; exact hal.block
    refine ⟨i, j, (D.block F).length, (pad ++ D.block K).length,
      ?_, mid.active H hi ht, ?_⟩
    · rw [List.length_append, List.length_append, ← Nat.add_assoc]
      rfl
    · intro h k color sel bin hb
      have dock : (D.env b).plan.dock (h, color) bin = b.place (Stage.stage a (h, k, bin)) := by
        rw [Stage.bay a h sel hb]; exact H.dock ..
      rw [dock]
      exact ⟨left.sealed b (before (h, k, bin)), right.sealed b (after (h, k, bin))⟩

theorem build (c : Codec s) (ops : List (Op s.cfg)) (h : mids ops = 0) :
    Built b c (3 * ops.length) ops := by
  induction ops with
  | nil => exact Built.nil
  | cons op ops ih =>
    rw [mids_cons] at h
    obtain ⟨hop, tail_ok⟩ := Nat.add_eq_zero_iff.mp h
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    cases op with
    | «seal» op => exact (H.sealing c op).append (ih tail_ok)
    | call a => exact (H.call c a).append (ih tail_ok)
    | mid => exact (Nat.succ_ne_zero _ hop).elim

end Live

/-! ## Excursion -/

/-- A segment implementing mid and giving our layout. -/
structure Portal (b : Bench s) (x : s.cfg.Port ↪ s.cfg.Addr) (k : ℕ) (ts : List s.Tok) : Prop where
  around : Around b k ts
  wait (y) : y ∉ Set.range x → s.sealed ts (b.place (s.cell y)) (b.place (s.cell y))
  mid (i) : ∃ l r, ts = l ++ (s.air :: r) ∧ l ≠ [] ∧ r ≠ [] ∧
    s.send i l (b.place (s.cell (x i))) (i.val.model s.cfg.M false) ∧
    s.send i r (i.val.ghost.G.trans (i.val.model s.cfg.M true)) (b.place (s.cell (x i)))

lemma Steps.loosen {ts f g} (h : s.sealed ts f g) (H : Live b) {i} : s.send i ts f g := by
  induction ts generalizing f with
  | nil => exact h
  | cons t ts ih =>
    obtain ⟨_, ⟨⟨L, hl, he⟩, v, hv, hc, hm, hg⟩, hr⟩ := h
    refine Steps.cons ⟨⟨L, hl.trans ?_, he⟩, v, hv, hc, hm.mono_left (H.band i), hg⟩ (ih hr)
    have hN : (1:ℝ) ≤ s.cfg.N := Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans H.two)
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hN)).trans (one_le_pow₀ (one_le_pow₀ hN))

namespace Portal

variable {x : s.cfg.Port ↪ s.cfg.Addr} {k : ℕ} {ts : List s.Tok}

lemma extend (h : Portal b x k ts) (H : Live b) {u v i}
    (hu : Pause b u) (hv : Pause b v) (hlen : u.length = i * blockSize s.n) :
    Portal b x (i+k) (u ++ ts ++ v) where
  around := h.around.extend hu.clean hv.clean hlen
  wait y ne := ((hu.stays _).append (h.wait y ne)).append (hv.stays _)
  mid i := by
    obtain ⟨l, r, rfl, hl, hr, left, right⟩ := h.mid i
    refine ⟨u ++ l, r ++ v, ?_, List.append_ne_nil_of_right_ne_nil _ hl,
      List.append_ne_nil_of_left_ne_nil hr _,
      ((hu.stays _).loosen H).append left, right.append ((hv.stays _).loosen H)⟩
    simp only [List.append_assoc, List.cons_append]

lemma runs (h : Portal b x k ts) {c : Codec s} {D : Book c} {p q}
    (sync : Steps D.beat ts p q) (v : (D.env b).Valid) :
    (D.env b).Excursion p q ts.length x where
  wait y ne := sync.sealed b (h.wait y ne)
  mid i := by
    obtain ⟨l, r, rfl, hl, hr, left, right⟩ := h.mid i
    obtain ⟨g, lsync, rest⟩ := sync.split
    obtain ⟨_, ⟨ht, rfl⟩, rsync⟩ := rest
    obtain rfl := (v.air g).mp ht
    obtain ⟨u, hu, out, lh⟩ := lsync.send b left
    obtain ⟨w, hw, back, rh⟩ := rsync.send b right
    refine ⟨u, w, ?_, ?_, ?_, out, back, List.forall_mem_append.mpr ⟨lh, rh⟩⟩
    · rintro rfl
      exact hl (List.length_eq_zero_iff.mp hu.symm)
    · rintro rfl
      exact hr (List.length_eq_zero_iff.mp hw.symm)
    · rw [List.length_append, List.length_cons, hu, hw, Nat.add_assoc, Nat.add_comm 1]

end Portal

namespace Live

variable (H : Live b)
include H

/-- Samples listing representatives for all ticking tokens. -/
lemma samples :
    ∃ ts, Clean s ts ∧ ts.length ≤ resolution s.n ∧ b.samples ts ∧
      ∀ y, s.sealed ts (b.place (s.cell y)) (b.place (s.cell y)) := by
  classical
  have := H.finite_tok
  let := Fintype.ofFinite s.Tok
  let u := Finset.univ.filter (fun t => s.internal t ∧ b.idles t)
  have h (t) : t ∈ u.toList ↔ s.internal t ∧ b.idles t := by
    simp only [Finset.mem_toList, u, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨u.toList, fun t ht => ((h t).mp ht).1, ?_, ?_, ?_⟩
  · have hc := Finset.card_le_univ u
    rw [← Nat.card_eq_fintype_card] at hc
    rw [Finset.length_toList]
    exact hc.trans ((Nat.le_add_right _ _).trans H.alphabet)
  · exact fun t shot hm => (h _).mpr (H.shots t shot hm)
  · exact fun y => Steps.stays fun t ht => ((h t).mp ht).2 _ (s.work_cell y)

/-- Sealed staging to/from bridgeheads. -/
lemma bridge (x : s.cfg.Port ↪ s.cfg.Addr) :
    ∃ stage : s.cfg.Addr → s.Record,
      (∀ i, stage (x i) = b.target i) ∧
      (∀ y ∉ Set.range x, stage y = s.cell y) ∧
      Can b (cap s.n 2) s.cell stage ∧ Can b (cap s.n 2) stage s.cell := by
  classical
  let stage y := if h : y ∈ Set.range x then b.target h.choose else s.cell y
  have ne i y : b.target i ≠ s.cell y := fun e => H.target i (e ▸ s.work_cell y)
  have hi : Injective stage := by
    intro y z e
    unfold stage at e
    split at e <;> split at e
    · rename_i hy hz
      exact hy.choose_spec.symm.trans ((congrArg x (b.target.injective e)).trans hz.choose_spec)
    · exact (ne _ _ e).elim
    · exact (ne _ _ e.symm).elim
    · exact s.cell_inj e
  have := H.ports
  let := Fintype.ofFinite s.cfg.Port
  let v := Finset.univ.map x
  have count : resolution s.n * v.card ≤ cap s.n 2 := by
    rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact ((H.small le_rfl).mul (H.small H.port_count)).le
  have stay y (hy : y ∉ v) : stage y = s.cell y :=
    dite_eq_right (by rintro ⟨i, rfl⟩; exact hy (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  refine ⟨stage, ?_, fun _ h => dite_eq_right h,
    (H.rewrite_all s.cell_inj hi v (fun y h => (stay y h).symm)).mono count,
    (H.rewrite_all hi s.cell_inj v stay).mono count⟩
  intro i
  have h : x i ∈ Set.range x := ⟨i, rfl⟩
  exact (dite_eq_left h).trans (congrArg _ (x.injective h.choose_spec))

/-- Excursion in one row (the first of a frame).
Check that we have room also to put active sample slots up front
and pad to the exact required air time. Token and path layout:

* samples, padding,
* stage to bridgeheads,
* the fixed Gap layout (send, air, receive),
* stage back from bridgeheads.
-/
lemma portal (x : s.cfg.Port ↪ s.cfg.Addr) :
    ∃ ts, Portal b x 0 ts ∧ ts.length ≤ cap s.n 2464 := by
  obtain ⟨samples, clean, hs, allShots, stays⟩ := H.samples
  obtain ⟨dest, hit, miss, fwd, rev⟩ := H.bridge x
  obtain ⟨stage, len, stageClean, go⟩ := H.can_exact fwd
  obtain ⟨restore, len', restoreClean, back⟩ := H.can_exact rev
  have sb := H.small hs
  have mb : Budget s.n 2 stage.length := ⟨H.two, len.le⟩
  have lb := H.small ((Nat.le_add_right _ _).trans H.short)
  have rb := H.small ((Nat.le_add_left _ _).trans H.short)

  -- Put samples first (in active slots); pad so gate exactly on time.
  have space : samples.length + stage.length + b.send.length ≤ cap s.n 10 :=
    (((sb.add mb).add lb).mono (by decide)).le
  obtain ⟨pad, hp, pause⟩ := H.pause_for
    (cap s.n 10 - (samples.length + stage.length + b.send.length))
  let lead := samples ++ pad ++ stage
  let l := lead ++ b.send
  let r := b.recv ++ restore
  have hlen : l.length = cap s.n 10 := by
    rw [show l = samples ++ pad ++ stage ++ b.send from rfl,
      List.length_append, List.length_append, List.length_append,
      Nat.add_comm samples.length, Nat.add_assoc pad.length, Nat.add_assoc,
      hp, Nat.sub_add_cancel space]
  have leadClean : Clean s lead := (clean.append pause.clean).append stageClean

  have around : Around b 0 (l ++ s.air :: r) := by
    constructor
    · have el : l = lead ++ b.pre ++ b.left := (List.append_assoc ..).symm
      have er : r = b.right ++ (b.post ++ restore) := List.append_assoc ..
      refine ⟨lead ++ b.pre, b.post ++ restore, ?_,
        leadClean.append H.pre, Clean.append H.post restoreClean, ?_⟩
      · rw [el, er]
      · rw [← el, hlen, Nat.zero_mul, Nat.zero_add]
    · refine ⟨[], samples, pad ++ (stage ++ (b.send ++ s.air :: r)),
        ?_, (Nat.zero_mul _).symm, (sb.mono (by decide)).le, allShots⟩
      simp only [l, lead, List.append_assoc, List.nil_append]

  refine ⟨_, ⟨around, ?_, ?_⟩, ?_⟩
  · intro y hy
    have e : l ++ s.air :: r = lead ++ (b.send ++ [s.air] ++ b.recv) ++ restore := by
      simp only [l, r, List.append_assoc, List.cons_append, List.nil_append]
    rw [e]
    have first := ((stays y).append (pause.stays _)).append (go y)
    have last := back y
    rw [miss y hy] at first last
    exact (first.append (Steps.stays
      (fun t ht => H.idles t ht _ (s.work_cell y)))).append last
  · intro i
    have ne : restore ≠ [] := List.ne_nil_of_length_pos
      (by rw [len']; exact cap.pos ..)
    have first := ((stays (x i)).append (pause.stays _)).append (go (x i))
    have last := back (x i)
    rw [hit] at first last
    exact ⟨l, r, rfl, List.ne_nil_of_length_pos (by rw [hlen]; exact cap.pos ..),
      List.append_ne_nil_of_right_ne_nil _ ne, (first.loosen H).append (H.send i),
      (H.recv i).append (last.loosen H)⟩
  · rw [List.length_append, List.length_cons, hlen, show r = b.recv ++ restore from rfl,
      List.length_append, len']
    exact (((H.budget 10).add ((rb.add (H.budget 2)).add H.unit)).mono (by decide)).le

/-- Implement excursion in one frame plus any requested idle frames
before and after. -/
theorem excursion (c : Codec s) (x : s.cfg.Port ↪ s.cfg.Addr) (i j : ℕ) :
    ∃ Fs, Fs.length = i + 1 + j ∧ Correct b c Fs [.mid x] ∧
      ∀ D : Book c, Around b i (D.emit Fs) := by
  obtain ⟨core, hc, len⟩ := H.portal x
  obtain ⟨F, hF⟩ := H.once c len
  obtain ⟨l, el, hl⟩ := H.idle_frames c i
  obtain ⟨r, er, hr⟩ := H.idle_frames c j
  let Fs := l ++ [F] ++ r
  have ef : Fs.length = i + 1 + j := by
    simp only [Fs, List.length_append, el, er, List.length_cons, List.length_nil]
  have h (D : Book c) : Portal b x i (D.emit Fs) := by
    obtain ⟨pad, e, hp⟩ := hF D
    have size : (D.emit l).length = i * blockSize s.n := by rw [D.length_emit, el]
    have p := hc.extend H (hl D) (hp.append (hr D)) size
    simpa only [Fs, Book.emit_append, Book.emit_single, e, List.append_assoc, Nat.add_zero]
      using p
  refine ⟨Fs, ef, Correct.single ?_ (fun D _ _ _ => (h D).runs), fun D => (h D).around⟩
  rw [ef]
  exact Nat.add_pos_left (Nat.succ_pos _) _

end Live

/-! ## Assembly -/

private lemma split_mids {cfg : Config d} {ops : List (Op cfg)} (h : mids ops = 1) :
    ∃ l x r, ops = l ++ [.mid x] ++ r ∧ mids l = 0 ∧ mids r = 0 := by
  induction ops with
  | nil => cases h
  | cons op ops ih =>
    rw [mids_cons] at h
    by_cases e : op.mids = 0
    · rw [e, zero_add] at h
      obtain ⟨l, x, r, eq, hl, hr⟩ := ih h
      exact ⟨op :: l, x, r, by rw [eq]; rfl, by rw [mids_cons, e, hl], hr⟩
    · cases op with
      | mid x =>
        change 1 + mids ops = 1 at h
        exact ⟨[], x, ops, rfl, rfl, Nat.add_left_cancel h⟩
      | _ => exact (e rfl).elim

private lemma pad_frames {n l r a g : ℕ}
    (h : l + 1 + r ≤ n) (ha : a ≤ 3*l) (hg : g ≤ 3*r)
    (hN : 16 + 8*n ≤ resolution n) :
    ∃ i j, a + i = 3*n ∧ a + (i + 1 + j) + g = resolution n := by
  exact ⟨3*n - a, resolution n - (3*n + 1 + g), by omega⟩

/-- Every live bench is programmable. -/
public theorem Live.programmable (H : Live b) : Programmable s.cfg := by
  intro ops hlen hm
  obtain ⟨l, x, r, rfl, hml, hmr⟩ := split_mids hm
  rw [List.length_append, List.length_append] at hlen
  obtain ⟨c⟩ := H.codec
  obtain ⟨left, el, hl, cl⟩ := H.build c l hml
  obtain ⟨right, er, hr, cr⟩ := H.build c r hmr
  obtain ⟨i, j, he, hall⟩ := pad_frames (n := s.n) hlen el er H.resolution_lb
  obtain ⟨middle, em, mid, layout⟩ := H.excursion c x i j
  refine ((hl.append mid).append hr).drive H ?_ ?_
  · rw [List.length_append, List.length_append, em]
    exact hall
  · intro D
    rw [D.emit_append, D.emit_append, ← he]
    exact (layout D).extend (cl D) (cr D) (D.length_emit _)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit
