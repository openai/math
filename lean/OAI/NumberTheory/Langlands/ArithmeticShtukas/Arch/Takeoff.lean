module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Beam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Ward
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Compatible Wake era syntax at uniform-dress ports

SSP-reading supplies a runway at sunlit scopes (`takeoff`).
And bell identification is literal: expansion-wire input unit
is already the spool unit. Socket hom on any drift with this kind
of port hits the given AirPeg's iso on the nose.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open LatticeModifications Couture Emission SSP Galley Galley.Brine Filter

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D K}
  {S T : WireSys K} (d : RankDress S k) (e : RankDress T k)
variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  (t : Trip d U)

private lemma short (X : I → K) :
    (harbor d t).Short ((harbor d t).std X) ↔
      (U.ranked _).ok (fun i => d.position.wire (X i)) := by
  rw [U.ranked_ok]
  change (∃ c, ∀ᶠ i in U.f, (salt d).B.rank (d.expand (X i)) ≤ c) ↔ _
  simp_rw [← Salt.len_t]
  rfl

private def obj (X : (harbor d t).Bark) : d.position.Obj U :=
  ⟨_, (short d t _).mp X.2⟩

private lemma unity :
    Bark.tallUnity (harbor d t) = (d.position.unity U).hom := by
  change (harbor d t).plan.map _ _ _ = (harbor d t).plan.map _ _ _
  apply congrArg
  funext
  exact Mor.seq_aid d.m.wire.unit.hom

private lemma mul (X Y : (harbor d t).Bark) :
    X.tallMul Y = (Case.mul (obj d t X) (obj d t Y)).hom := by
  change (harbor d t).plan.map _ _ _ = (harbor d t).plan.map _ _ _
  apply congrArg
  funext i
  exact Mor.seq_aid (d.m.wire.mul (X.1 i) (Y.1 i)).hom

variable {t} {t' : Trip e V} {b : U.Branch V}
  {c : SSP.Chart J d.position e.position}
  {g : Gate t.stock t'.stock} (r : g.Reads (h := d.console.scales) (k := e.console.scales) b.base c)

/-- One Castor per reading. -/
def castor :
    Castor (x := harbor d t) (y := harbor e t') g b.base where
  short X := (short e t' _).mpr (r.ok (obj d t X))
  iso X := r.iso (obj d t X)
  unit := by rw [unity,unity]; exact r.unit
  tensor X Y := by rw [mul,mul]; exact r.tensor (obj d t X) (obj d t Y)

variable {z : Bow (harbor d t)} {w : Bow (harbor e t')}

private theorem compatible (p : Scope z.rod b w.rod)
    (whole : p.Whole) (tone : ∀ᶠ i in U.f, ∀ good, Tone d e c (p.foot i good).src) :
    (castor d e r).Compatible (z := z) (w := w) p := by
  intro X Y f h matchMe
  exact r.natural (obj d t X) (obj d t Y) f h <|
    paste d e b c X.1 Y.1 f h (by
      filter_upwards [tone,matchMe,whole] with i ht m good
      exact (Tone.rel d e (ht good) _ _).mp (m good))

include r in
/-- A palette flight at any licensed scope, along a chart-reading gate.
Also puts the Sunlit scopes at the buyer's disposal, hence their
`issues` e.g. for `Coast` at any fixed bank. -/
theorem takeoff (carry : g.Carries b.base)
    (p : Scope z.rod b w.rod) (whole : p.Whole)
    (h : ∀ᶠ i in U.f, ∀ good, Sunlit d e c (p.foot i good).src) :
    ∃ R : Runway z w g p, R.k = castor d e r := by
  exact ⟨{
    whole := whole
    closed := h.mono fun _ hi good => (hi good).closed
    issues _ _ le bank := h.mono fun _ hi good =>
      (hi good).issues (.of_forall fun _ => le) (.of_forall fun _ => bank)
    k := castor d e r
    latch := compatible d e r p whole (h.mono fun _ hi good => (hi good).tone)
    carries := carry
  },rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open LatticeModifications Couture Emission SSP Galley Galley.Brine Filter DG PIT Supply

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D K}
  {S T : WireSys K} (d : RankDress S k) (e : RankDress T k)
variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  (t : Trip d U)


private lemma core_unity :
    Bark.tallUnity (harbor d t) = (harbor d t).t.unit.hom := by
  rw [Bark.tallUnity_eq]
  change _ ≫ₐ (harbor d t).t.map (aid (tUnit _)) = _
  rw [AF.map_aid,Mor.seq_aid]

variable {d e t} {t' : Trip e V}
  {g : Gate (harbor d t).W (harbor e t').W}

private lemma cover_unit {π} (c : Castor (x := harbor d t) (y := harbor e t') g π) :
    c.cover (Bark.unit _) = Cover.unit g := by
  apply Ferry.ext
  apply congrArg ((harbor e t').W.F.map)
  apply (pegleg g).j.unit.hom_seq_eq_iff.mp
  have h := c.unit
  rw [core_unity,core_unity, ← Mor.seq_assoc] at h
  exact h

variable {T₁ : Theme I} {T₂ : Theme J}
  (p : Port (harbor d t) T₁) (p' : Port (harbor e t') T₂)
  {L : Layout Ω} {F : Face} {c : Seal.Mode}
  {b : U.Branch V} {a : Shift (p.years L) b (p'.years L)}
  {m : T₁.Records} {n : T₂.Records}


/-- RHS in `chime_raw` at this vessel **is** the warm speech. -/
theorem warm_send {u : Ω.Move} (hm : Snug L u) (f : I → Shelf d.console.w) :
    (vessel p L c F m).send ((wrap (harbor d t) hm f).arrow ∅) =
      chant (p.years L) U c F m ((knob d p hm).note f) := rfl

theorem socket_drift [WakeLaw] [Db.Law] [Ω.Pulls] [U.CI] [V.CI]
    (R : Runway (p.bow m) (p'.bow n) g (a.calendar.scope m n))
    (perm : Permit p p' a c F m n) (peg : AirPeg a c F m n) :
    Socket (drift p p' R perm peg) peg.iso := by
  have h := (drift p p' R perm peg).core ∅ (Bark.unit _)
  rw [cover_unit] at h
  exact h.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
