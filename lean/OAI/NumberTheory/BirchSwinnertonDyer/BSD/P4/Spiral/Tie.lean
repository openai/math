module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Enter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Beacon

/-!
# Tie up at a berth

A `Slip` names one of the realization functors on restricted stars:
global, Betti, any local Laurent, or closed disc away from S. At each
precision the étale comparison identifies the slot with the corresponding
raw node on ice coefficients (assuming Open). The star bridge here holds on any raw
sheet; in applying to the actual axis models we use the base sheet on the
Basin axis.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Spiral

open P2 P3.Raw Common Shore

/-- Choice of berth. -/
inductive Slip (S : Finset Nat.Primes)
  | bay
  | betti
  | place (v : Place ℚ)
  | disc (w : Nat.Primes) (h : w ∉ S)

namespace Slip

variable {S : Finset Nat.Primes} (s : Slip S) (R : Realization) (p : Nat.Primes)

abbrev node : Slip S → Node
  | bay => .glob S
  | betti => .laur arch
  | place v => .laur v
  | disc w _ => .disc w

abbrev berth : Slip S → Restrict R S ⥤ ℕᵒᵖ ⥤ R.sat.RAb
  | bay => bays R p S
  | betti => shoreward R S (buoys R p)
  | place v => shoreward R S (waves R p v)
  | disc _ h => reefs R p h

instance : (s.berth R p).Additive := by
  cases s <;> unfold berth <;> infer_instance

@[expose] def Open : Slip S → Prop
  | bay => p ∈ S
  | disc w _ => p ≠ w
  | _ => True

variable {s p} in
lemma Open.loose (h : s.Open p) : s.node.panel.Loose p := by
  cases s with
  | bay => exact .mero h
  | disc _ _ => exact .jet h _
  | _ => exact .laur _ _

variable {R} (X : Shore R)

abbrev slot := (s.berth R p).obj (X.restrict S)

/-- Cutoff leg to the slot at one precision. -/
@[expose] def leg (q : ℝ) (n : ℕᵒᵖ) :
    s.node.panel.obj ((X.test p n).X q) ⟶ (s.slot p X).obj n :=
  match s with
  | bay => (X.bayι p (Splaces ℚ S) q).app n
  | betti => (X.waveι p arch q).app n ≫ (X.waveToBetti p).app n
  | place v => (X.waveι p v q).app n
  | disc w _ => (X.reefι p (.finite w) q).app n

lemma isIso_leg (u : X.Buoyant p) (h : s.Open p) (q n) : IsIso (s.leg p X q n) := by
  cases s with
  | bay =>
    have := u.bayι_iso (S := Splaces ℚ S) h q
    exact inferInstanceAs (IsIso ((X.bayι p _ q).app n))
  | betti =>
    have := u.waveι_iso arch q
    exact inferInstanceAs (IsIso ((X.waveι p arch q).app n ≫ (X.waveToBetti p).app n))
  | place v =>
    have := u.waveι_iso v q
    exact inferInstanceAs (IsIso ((X.waveι p v q).app n))
  | disc w _ =>
    have := u.reefι_iso (v := .finite w) (fun e => h (Place.finite.inj e.symm)) q
    exact inferInstanceAs (IsIso ((X.reefι p (.finite w) q).app n))

@[reassoc] lemma rinse_leg (q) {i j} (u : i ⟶ j) :
    s.node.panel.map _ (s.node.panel.ready (X.rinse_fits p q u)) ≫ s.leg p X q j =
      s.leg p X q i ≫ (s.slot p X).map u := by
  cases s with
  | bay => exact X.rinse_bayι ..
  | place _ => exact X.rinse_waveι ..
  | disc _ _ => exact X.rinse_reefι ..
  | betti =>
    change ((X.rinse p q u).localMap arch).mapL ≫
      (X.waveι p arch q).app j ≫ (X.waveToBetti p).app j =
      ((X.waveι p arch q).app i ≫ (X.waveToBetti p).app i) ≫ _
    rw [X.rinse_waveι_assoc, NatTrans.naturality, Category.assoc]

@[reassoc] lemma inc_leg {q r} (h : q ≤ r) (n) :
    s.node.panel.map _ (s.node.panel.ready ((X.test p n).fits h)) ≫ s.leg p X r n =
      s.leg p X q n := by
  cases s with
  | bay => exact X.bayι_comm ..
  | place _ => exact X.waveι_comm ..
  | disc _ _ => exact X.reefι_comm ..
  | betti => exact X.waveι_comm_assoc p arch n h ((X.waveToBetti p).app n)

section
variable {X} {Y : Shore R} {f : X.restrict S ⟶ Y.restrict S}
  {q r : ℝ} {m : X.X q ⟶ Y.X r} {h : Wet m} (e : f.under.Rep (smooth m h))

include e in
lemma smooth_ready (n) : s.node.panel.Ready (hear p n m) := by
  intro v d w
  cases s with
  | bay =>
    obtain ⟨hw,rfl⟩ := w
    exact e.smooth_integral p f.mem n v hw
  | disc _ k =>
    obtain ⟨rfl,rfl⟩ := w
    exact e.smooth_allows p (f.mem _ k) n
  | _ => exact w.elim

@[reassoc] lemma leg_berth (n) :
    s.leg p X q n ≫ ((s.berth R p).map f).app n =
      s.node.panel.map _ (s.smooth_ready p e n) ≫ s.leg p Y r n := by
  cases s with
  | bay => exact e.bayι_smooth p f.mem n
  | place v => exact e.waveι_smooth p v n
  | disc _ k => exact e.reefι_smooth p (f.mem _ k) n
  | betti =>
    have a : (f.under.mapWave p arch).app n ≫ (Y.waveToBetti p).app n =
        (X.waveToBetti p).app n ≫ ((currents R p).map f.under.betti).app n :=
      NatTrans.congr_app (Hom.mapWave_waveToBetti p f.under) n
    change ((X.waveι p arch q).app n ≫ (X.waveToBetti p).app n) ≫
      ((currents R p).map f.under.betti).app n = _
    rw [Category.assoc, ← a, e.waveι_smooth_assoc]
    rfl

end

end Slip

variable {C : Context} (D : Sheet C)

section
variable {a : Spokes} (ha : Valid C a) (A : Primary) (p : Nat.Primes)

/-- Shore on a raw star. -/
abbrev marina : Shore C.R :=
  (D.valid ha).shore A

include ha in
lemma clear_portal (c n) :
    (D.portal a A c p n).Clear (.finite p) := by
  have := D.isIso_portal ha A c p n
  refine .of_inverse _ (IsIso.hom_inv_id _) (IsIso.inv_hom_id _)
    (fun v _ => D.portal_fits ha A c p n v) (fun v e => ?_)
  have ef : v ≠ .finite (ratPlace p) := e
  simpa [Primary.credit,ef] using D.portal_inv_fits ha A c p n v

lemma buoyant_marina : (marina D ha A).Buoyant p :=
  fun n => Tide.Anchored.of_clear (T := (marina D ha A).test p n) (fun q => D.portal a A q p n.unop)
    (fun q => clear_portal D ha A p q n.unop)
    (fun e => D.portal_rise ha e A p n.unop)

end

variable (C) in
lemma buoyant_buoy (a : C.Coast) (A p) : (C.buoy A a).Buoyant p :=
  buoyant_marina (.base C) (a := a.val.uniform)
    ⟨a.property.1, fun _ => .const _⟩ A p

lemma beacon (B : Basin) (A p) : B.Lights A p :=
  fun a => buoyant_buoy _ a A p

namespace Slip
variable {S : Finset Nat.Primes}
  (s : Slip S) (a : P3.Raw.Wheel C s.node)
  (A : Primary) (p : Nat.Primes)

abbrev post : Restrict C.R S :=
  (marina D a.valid A).restrict S

/-- Portal entry with cutoff codomain. -/
abbrev gangway (q : ℝ) (n : ℕ) :
    (D.V a).obj (A.obj.floe p n) ⟶
      s.node.panel.obj (((marina D a.valid A).test p (op n)).X q) :=
  D.enter a A q p n

/-- Read the raw node in its arithmetic slot. -/
def tie (n : ℕ) :
    (D.V a).obj (A.obj.floe p n) ⟶ ((s.berth C.R p).obj (s.post D a A)).obj (op n) :=
  s.gangway D a A p 0 n ≫ s.leg p (marina D a.valid A) 0 (op n)

@[reassoc] lemma enter_leg (q : ℝ) (n) :
    s.gangway D a A p q n ≫ s.leg p (marina D a.valid A) q (op n) = s.tie D a A p n := by
  suffices h : ∀ r t : ℝ, r ≤ t →
      s.gangway D a A p r n ≫ s.leg p (marina D a.valid A) r (op n) =
        s.gangway D a A p t n ≫ s.leg p (marina D a.valid A) t (op n) from
    (h q _ (le_max_left q 0)).trans (h 0 _ (le_max_right q 0)).symm
  intro r t e
  rw [← inc_leg _ _ _ e]
  exact D.enter_rise_assoc a e A p n
    (s.node.panel.ready (((marina D a.valid A).test p (op n)).fits e)) _

lemma isIso_tie (h : s.Open p) (n) : IsIso (s.tie D a A p n) := by
  have : IsIso (s.gangway D a A p 0 n) := D.isIso_enter a A 0 p n h.loose
  have := s.isIso_leg p _ (buoyant_marina D a.valid A p) h 0 (op n)
  rw [tie]
  infer_instance

@[reassoc] lemma thaw_tie {n m : ℕ} (u : op n ⟶ op m) :
    (D.V a).map (A.obj.thaw p u) ≫ s.tie D a A p m =
      s.tie D a A p n ≫ ((s.berth C.R p).obj (s.post D a A)).map u := by
  symm
  rw [tie, tie, Category.assoc, ← s.rinse_leg p (marina D a.valid A) 0 u]
  exact D.enter_melt_assoc a A 0 p u
    (s.node.panel.ready ((marina D a.valid A).rinse_fits p 0 u)) _

variable {A}

@[reassoc] lemma floe_tie {A' : Primary} (f : A.obj ⟶ A'.obj)
    (g : s.post D a A ⟶ s.post D a A')
    (q : ℝ)
    {w : Wet (X := marina D a.valid A) (Y := marina D a.valid A') (q := q) (r := q)
      (Ribbon.arrow C _ _ f.matrix)}
    (e : g.under.Rep (smooth _ w)) (n) :
    (D.V a).map (f.floe p n) ≫ s.tie D a A' p n =
      s.tie D a A p n ≫ ((s.berth C.R p).map g).app (op n) := by
  symm
  rw [← s.enter_leg D a A p q, ← s.enter_leg D a A' p q, Category.assoc,
    s.leg_berth p e]
  exact D.enter_map_assoc a (A := A) (B := A') f q p n (s.smooth_ready p e (op n)) _

variable (A) {D} {E : Sheet C} {b : P3.Raw.Wheel C s.node}

@[reassoc] lemma switch_tie (f : D ≤ E) (h : a.val ≤ b.val)
    (g : s.post D a A ⟶ s.post E b A)
    {q r} (c : a.val.CanSwitch b.val q r)
    {w : Wet (X := marina D a.valid A) (Y := marina E b.valid A) (q := q) (r := r)
      (Ribbon.res C _ _)}
    (e : g.under.Rep (smooth _ w))
    (n) {z : Paint → (A.obj.floe p n ⟶ A.obj.floe p n)}
    (l : s.node.Label b.val.face z)
    (k : ∀ x, Good b.val x →
      z x = (A.obj.ice p n).spin (x b.val.root * (x a.val.root)⁻¹)) :
    (move f le_rfl h).app _ ≫ E.act b z ≫ s.tie E b A p n =
      s.tie D a A p n ≫ ((s.berth C.R p).map g).app (op n) := by
  symm
  rw [← s.enter_leg D a A p q, ← s.enter_leg E b A p r, Category.assoc, s.leg_berth p e]
  exact Sheet.enter_switch_of_assoc (a := a) (b := b) f h c A p n
    (s.smooth_ready p e (op n)) l k _

section
variable (D) (a' : P3.Raw.Wheel C (.glob S))

@[reassoc] lemma jump_tie (v : Place ℚ) (e : Node.glob S ≤ Node.laur v) (n) :
    (D.jump a'.val e).app _ ≫ (place (S := S) v).tie D (a'.up e) A p n =
      bay.tie D a' A p n ≫ ((marina D a'.valid A).loc p (Splaces ℚ S) v).app (op n) := by
  let X := marina D a'.valid A
  symm
  change (bay.gangway D a' A p 0 n ≫ (X.bayι p (Splaces ℚ S) 0).app (op n)) ≫
    (X.loc p (Splaces ℚ S) v).app (op n) = _
  rw [Category.assoc, bayι_loc, ← Node.jump_laur _ e]
  exact D.enter_jump_assoc a' A 0 p n e ((X.waveι p v 0).app (op n))

@[reassoc] lemma tie_waveToBetti (b' : P3.Raw.Wheel C (.laur arch)) (n) :
    (place (S := S) arch).tie D b' A p n ≫ ((marina D b'.valid A).waveToBetti p).app (op n) =
      (betti (S := S)).tie D b' A p n :=
  Category.assoc _ _ _

@[reassoc] lemma jump_tie_betti (e : Node.glob S ≤ Node.laur arch) (n) :
    (D.jump a'.val e).app _ ≫ (betti (S := S)).tie D (a'.up e) A p n =
      bay.tie D a' A p n ≫ ((marina D a'.valid A).bayToBetti p (Splaces ℚ S)).app (op n) := by
  rw [← tie_waveToBetti, jump_tie_assoc, bayToBetti_eq, NatTrans.comp_app]

end

end Slip
end BSD.P4.Spiral

end OAI.NumberTheory.BirchSwinnertonDyer
