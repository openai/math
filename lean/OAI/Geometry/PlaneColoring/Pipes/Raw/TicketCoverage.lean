module
public import OAI.Geometry.PlaneColoring.Pipes.Raw
public import OAI.Geometry.PlaneColoring.Pipes.Panel
import OAI.Geometry.PlaneColoring.Pipes.ArrayPlan
import OAI.Geometry.PlaneColoring.Regal.MeshFacts

/-! Interpreting the raw ticket SAT problem. -/

open OAI.Tactic

noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Raw
open Fan FiniteModel Book Pipes.Tree Regal

lemma ix_val (d : GapI) (sp : Spine) :
    (ix d sp).toNat = d.toNat * 128 + sp.toNat := by revert d sp; decide

section
variable {s : Stage} {k : Ticket} (hi : s.ix = ix k.d k.sp)
include hi

lemma exact_ix {d sp} (h : s.In (ix d sp) (ix d sp)) :
    d = k.d ∧ sp = k.sp := by
  unfold Stage.In at h
  rw [hi] at h
  have e := Nat.le_antisymm h.1 h.2
  rw [ix_val, ix_val] at e
  have : sp.toNat < 128 := sp.isLt
  have : k.sp.toNat < 128 := k.sp.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;> omega

lemma case_ix {d} {a : Bool}
    (h : s.In (ix d (if a then 0 else 90)) (ix d (if a then 89 else 127))) :
    d = k.d ∧ a = k.sp.valid := by
  unfold Stage.In at h
  rw [hi] at h
  change (_ : FiniteModel.Ix).toNat ≤ _ ∧ (_ : FiniteModel.Ix).toNat ≤ _ at h
  rw [ix_val, ix_val, ix_val] at h
  have : k.sp.toNat < 128 := k.sp.isLt
  change d = k.d ∧ a = decide (k.sp.toNat < 90)
  cases a <;> simp at h ⊢
  all_goals constructor; swap; omega
  all_goals apply BitVec.eq_of_toNat_eq; omega
end

section Mesh
open MeshFacts

def tap {H : Cover} (s : Score H) {p : Plan} (i : p.Slot) (e : End) (f : Bool) : Pipe :=
  Wire.read p s i (step e f).1 (step e f).2

lemma tap_at {H} (s : Score H) {p : Plan} (i : p.Slot) (v : V) (d : D)
    (hv : v.safe) (hd : d.ok p.lot) :
    tap s i (v,d) = Panel.pair s (p.point i v) (p.angle i d) := by
  funext f; cases f
  · rfl
  · simp only [tap, step, ↓reduceIte, Panel.pair, Wire.read]
    rw [point_step i ⟨hv,hd⟩, angle_opp i hd]

def start (b : Bool) : V := if b then rootV.step 0 else rootV

lemma start_safe (b : Bool) : (start b).safe := by
  cases b
  · exact rootV_safe
  · unfold V.safe V.safeAt SafeCoeff
    decide

lemma safe (b : Bool) (d : GapI) : ((start b).step (axis d)).safe := by
  unfold V.safe V.safeAt SafeCoeff; revert b d; decide

structure Placed (p : Plan) (z : Place) (k : Ticket) : Prop where
  valid : k.d.valid
  l : p.lot = lot k.d
  ix_eq : p.stage.ix = ix k.d k.sp
  pt : p.base = z.x
  a (i) : (p.angle i 0 : Ang) = z.a
  b (i) : (p.angle i (axis k.d) : Ang) = z.b

variable {p : Plan} {z : Place} {k : Ticket} (h : Placed p z k)
include h

lemma Placed.zero : (0 : D).ok p.lot := by
  rw [h.l]; exact (ArrayPlan.zero_fixed false k.d).1

variable {H} (s : Score H) (i : p.Slot)

lemma tap_hub : tap s i (rootV, 0) = Panel.pair s z.x z.a := by
  rw [tap_at s i _ _ rootV_safe h.zero, point_root, h.pt, h.a]

lemma pt_start (b : Bool) :
    p.point i (start b) = if b then z.x + Pipes.dir z.a else z.x := by
  cases b <;> simp only [start, Bool.false_eq_true, ↓reduceIte]
  · rw [point_root, h.pt]
  · rw [point_step i ⟨rootV_safe, h.zero⟩, point_root, h.pt, h.a]

lemma tap_edge (r t : Bool) :
    tap s i (edge k.d k.sp.valid r t) = Panel.read s z k r t := by
  have hd : (axis k.d).ok p.lot := by
    rw [h.l]
    exact (ArrayPlan.axis_fixed false h.valid).1
  rw [edge, ← start]
  cases t
  · simp only [Panel.read, Bool.false_eq_true, ↓reduceIte]
    split
    · rw [tap_at s i _ _ (start_safe _) hd, pt_start h, h.b]
    · rw [tap_at s i _ _ (start_safe _) h.zero, pt_start h, h.a]
  · have ok : (if r then (24 : D) else 0).ok p.lot := by
      cases r
      · exact h.zero
      · exact ⟨by decide, h.zero.2⟩
    have angle : (p.angle i (if r then 24 else 0) : Ang) =
        if r then z.a + 3 else z.a := by
      cases r
      · exact h.a i
      · exact (angle_opp i h.zero).trans (by rw [h.a]; rfl)
    simp only [Panel.read, ↓reduceIte]
    rw [tap_at s i _ _ (safe ..) ok, point_step i ⟨start_safe _, hd⟩,
      pt_start h, h.b, angle]

end Mesh

variable {k : Ticket}

lemma mode_reset (h : Quiet k ∨ Active k) : reset k := by
  rcases h with a | a
  · exact ⟨.inr a.c, .inr a.e⟩
  · exact ⟨or_iff_not_imp_left.mpr (a.zero false), or_iff_not_imp_left.mpr (a.zero true)⟩

lemma ticket_eq {t : Ticket} (hk : reset k) (ht : reset t)
    (hd : t.d = k.d) (hs : t.sp = k.sp)
    (ha : t.a = k.a) (hb : t.b = k.b)
    (hc : t.a.on → t.c = k.c) (he : t.b.on → t.e = k.e) :
    t = k := by
  have c : t.c = k.c := by
    by_cases h : t.a.on
    · exact hc h
    · rw [ht.1.resolve_left h, hk.1.resolve_left (ha ▸ h)]
  have e : t.e = k.e := by
    by_cases h : t.b.on
    · exact he h
    · rw [ht.2.resolve_left h, hk.2.resolve_left (hb ▸ h)]
  cases t; cases k
  exact Ticket.mk.injEq .. |>.mpr ⟨hd, hs, ha, hb, c, e⟩

variable {H : Cover} [H.Good] [H.HasParity]

def sig (s : Score H) (p : Plan) (z : Place) (k : Ticket) : RawSig p.stage where
  toCaseSig := Case.sig k (Panel.read s z k) (Wire.sig p s)
  hub _ f peg := (Layer.see (Panel.pair s z.x z.a f)).bit peg

variable {s : Score H} {p : Plan} {z : Place}

lemma tap_wire (i : p.stage.Slot) (e f peg) :
    wire (sig s p z k) i e f peg ↔ (Layer.see (tap s i e f)).bit peg :=
  Iff.rfl

lemma rules [Sound] (hp : Placed p z k) (h : Panel.Exact s z k)
    (miss : ¬ ∃ r : Ticket.Row, r < Ticket.rawN ∧ Ticket.read r = k) :
    Rules (sig s p z k) where
  cases_ok := Case.rules h.toSetup (Wire.rules p s)
  anchor_unit _ _ hi := fun _ => (exact_ix hp.ix_eq hi).2
  hub_wire _ _ := by
    intro i; rw [tap_wire, tap_hub hp s i]; rfl
  pivot_pin sp f peg u valid b := by
    intro i he
    change sp = k.sp at he; subst sp
    have v := Case.pin_sign (Panel.pair_twins s z.x z.a) (h.hub valid)
      (.leaf (Sound.valid_on (Sound.on_pivot valid false))) b
    exact v
  probe_wire d a _ _ _ _ hi := by
    obtain ⟨rfl, rfl⟩ := case_ix hp.ix_eq hi
    intro i; rw [tap_wire, tap_edge hp s i]; rfl
  excluded r hr reset hi := by
    unfold rowIx at hi
    obtain ⟨hd, hs⟩ := exact_ix hp.ix_eq hi
    intro i
    unfold ban
    by_contra! n
    rcases n with ⟨a, b, c, e⟩
    exact miss ⟨r, hr, ticket_eq (mode_reset h.mode) reset hd hs
      (leaf_eq a.2) (leaf_eq b.2) (fun x => leaf_eq (c x).2) (fun x => leaf_eq (e x).2)⟩

@[expose] public def Verified : Prop :=
  ∀ {st} (x : RawSig st), Rules x → Query x

lemma keep_self (h : Quiet k ∨ Active k) (d : k.d.valid) : keep k.d k.sp := by
  refine ⟨d, ?_⟩
  rcases h with a | a
  · refine ⟨?_, .inr a.gap⟩
    rw [a.sp]; exact (by decide : ∀ t, quietTag t < 94) _
  · exact ⟨(by decide : ∀ sp : Spine, sp.valid → sp < 94) _ a.valid, .inl a.valid⟩

def row (d : GapI) (sp : Spine) : Row := (d ++ sp).setWidth 32

lemma row_ok {d : GapI} (sp : Spine) (h : d.valid) :
    row d sp < 1536 ∧ queryD (row d sp) = d ∧ querySp (row d sp) = sp ∧
    (row d sp).setWidth 24 = ix d sp := by
  revert d sp; decide

lemma cover [Sound] (verified : Verified) (h : Panel.Exact s z k) :
    ∃ r : Ticket.Row, r < Ticket.rawN ∧ Ticket.read r = k := by
  obtain ⟨p, l, hi, pt, a, b⟩ := ArrayPlan.exists_plan false z.x (ix k.d k.sp) h.angle
  have d : k.d.valid := h.angle.symm ▸ valid_gapI _
  have hp : Placed p z k := ⟨d, l, hi, pt, a, b⟩
  by_contra miss
  obtain ⟨lt, ed, es, ei⟩ := row_ok k.sp d
  have q := verified _ (rules hp h miss) (row k.d k.sp) lt
  dsimp only at q
  rw [ed, es, ei] at q
  exact q (keep_self h.mode d) l hi p.home

public theorem ticket_in [Sound] [Census s] (verified : Verified)
    (h : Quiet k ∨ Active k) (m : Match s z k.square) :
    ∃ r : Ticket.Row, r < Ticket.rawN ∧ Ticket.read r = k :=
  cover verified (Panel.of_match h m)

end OAI.Geometry.PlaneColoring.Pipes.Raw
