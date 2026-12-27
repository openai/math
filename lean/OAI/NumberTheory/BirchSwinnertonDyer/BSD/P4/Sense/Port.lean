module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PinSelect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ZoneDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Readiness by stages of pin duration

Given the ability to lift, individually at each duration, any of
the matrix values occurring for the atom, build the operator with
pin selectors. Give the coherence argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat WZone
open scoped Classical

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {x y : Wrd I} {i : I} {v : Place ℚ} {s : Cut ℝ}

abbrev StaffAt (a : WAtom x y) (ps) :=
  Sat (S.slot x ps) (S.slot y ps) (STw.ofTT p a.cost)
abbrev Staff (a : WAtom x y) (z : WZone I) := S.StaffAt a (z.scuts p)

variable {S} {a : WAtom x y} {z : WZone I}

def Form (f : S.Staff a z) : Prop :=
  ∀ r ≤ z, ∀ g, a.Steady p S.n r g → ∀ h : S.Restr (z.scuts p) (r.scuts p),
    S.Display (f.descend (h x) (h y)) (a.testMat p S.n (a.key.label g))

lemma Form.compat (ha : a.WFAt p) {z' : WZone I} (hz : z.WFAt p) (hk : z.Fits a.key)
    (le : z ≤ z') {f : S.Staff a z} {g : S.Staff a z'}
    (hf : Form f) (hg : Form g) :
    g.descend (S.restr_zone le x) (S.restr_zone le y) = f := by
  apply S.detect_steady (f := .atom a) ha hz (by simpa)
  intro r hr h b hb w
  rw [Sat.descend_descend]
  exact (hg _ (hr.trans le) b hb ((S.restr_zone le).trans w)).unique (hf _ hr b hb w)
    (S.bright_zone h)

lemma ready_of_form (ha : a.WFAt p)
    (make : ∀ t, ∃ f : S.Staff a (a.key.withPin t).zone, Form f) :
    a.Ready S := by
  choose f hf using make
  let Base (t : Cut ℝ) (ps) := S.Restr ((a.key.withPin t).zone.scuts p) ps
  let run t ps (h : Base t ps) : S.StaffAt a ps := (f t).descend (h x) (h y)
  have compat ps {t t'} (le : t ≤ t') (h : Base t ps) (h' : Base t' ps) :
      run t' ps h' = run t ps h := by
    have e := Form.compat ha ((WKey.wfAt_zone ..).mpr (ha.key.withPin t))
      ((fits_withPin t).mp (fits_zone _)) (a.key.withPin_zone_mono le) (hf t) (hf t')
    unfold run
    rw [← e, Sat.descend_descend]
  let F ps : S.StaffAt a ps :=
    if h : ∃ t, Base t ps then run h.choose ps h.choose_spec else 0
  have eq t ps (h : Base t ps) : F ps = run t ps h := by
    have he : ∃ t, Base t ps := ⟨_,h⟩
    unfold F
    rw [dite_eq_left he]
    rcases le_total t he.choose with ht|ht
    · exact compat ps ht h _
    · exact (compat ps ht _ h).symm
  refine ⟨ha,F,?_⟩
  constructor
  · intro ps qs h hl
    obtain ⟨t,ht⟩ := hl
    have b : Base t ps := by simpa [Base]
    rw [eq t ps b, eq t qs (Restr.trans b h)]
    exact Sat.descend_descend ..
  · intro r g hg
    obtain ⟨t,le⟩ := hg.fits
    rw [eq t _ (S.restr_zone le)]
    exact hf t r le g hg (S.restr_zone le)

lemma ready_port (ha : a.WFAt p) (hk : a.key = .pin i v s)
    (lift : ∀ t g, ∃ f : S.Staff a (port i v t), S.Display f (a.testMat p S.n g)) :
    a.Ready S := by
  apply ready_of_form ha
  intro t
  rw [hk]
  let κ := ↥(Set.range (a.testMat p S.n))
  let J (g) : κ := ⟨a.testMat p S.n (a.key.label g), _, rfl⟩
  let test (r : WZone I) (j : κ) :=
    r ≤ port i v t ∧ ∃ g, a.Steady p S.n r g ∧ J g = j
  have mk (j : κ) : ∃ f : S.Staff a (port i v t), S.Display f j.val := by
    rcases j with ⟨_,g,rfl⟩
    exact lift t g
  refine Exists.elim (S.splice_display _ mk (fun r => r.scuts p) test le_rfl ?_
    (add_zero _).le) ?_
  · intro j
    obtain ⟨f,hf⟩ := S.pin_selector ha hk j.val t
    refine ⟨f,?_⟩
    rintro r _ ⟨hr,g,hg,rfl⟩ h
    rw [hf r hr g hg h]
    by_cases e : j = J g
    · rw [ite_eq_left e,ite_eq_left (congrArg Subtype.val e)]
      rfl
    · rw [ite_eq_right e,ite_eq_right (fun h => e (Subtype.ext h))]
  · exact fun f hf => ⟨f,fun r hr g hg => hf r (J g) ⟨hr,g,hg,rfl⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
