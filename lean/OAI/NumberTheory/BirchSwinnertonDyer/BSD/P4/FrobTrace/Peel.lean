module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display
import OAI.NumberTheory.BirchSwinnertonDyer.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Peeling a local fee and reading a pairing

Arithmetic arrows displaying their label palettes over edges. If the
labeling respects contacts at the pin, we can afford arbitrary fees
at x: peel them over the pin's sector. Subsequently both arrows
can meet on the joint slot, and we read out a common scalar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace

open P2 P3 SharedCat
open scoped SharedCat.Cut
open _root_.CategoryTheory CategoryTheory

section

variable {T U C K : Type*}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* C] [Abelian C] [Category* K] [Abelian K]

open QSlot

private lemma divide {X Y : T ⥤ C} {ps} {d e : Cut T} (le : d.val ≤ e.val)
    {q} (add : d + q = e)
    {f : Sat (QSlot X ps) (QSlot Y ps) e.val}
    {qs} (reg : Regular Y qs)
    {hx : Restr X ps qs} {hy} (eq : qs = q::ps)
    (van : f.descend hx hy = 0) :
    ∃ g : Sat (QSlot X ps) (QSlot Y ps) d.val, g.relax le = f := by
  subst qs
  rw [Sat.descend_eq_zero_iff,res_cons_pi] at van
  have v := (f.qslot_eq_zero_iff _).mpr van
  have k : e.val - q.val ≤ d.val := by rw [← add]; simp
  exact ⟨(f.divide reg.head v).relax k,by rw [Sat.relax_relax, Sat.divide_relax]⟩

private lemma lower_rel
    {F : C ⥤ K} {τ : TMap T U} {X X' : Sh I T C} {Y Y' : Sh I U K}
    {S : Txn F τ X Y} {S' : Txn F τ X' Y'}
    {d : T} {q : Cut T} {f : Sat X X' d} {g : Sat Y Y' (τ.lin d)}
    (le : d ≤ d + q.val) (reg : Reg Y' (τ.cut q))
    (r : S.Rel S' (f.relax le) (g.relax (OrderHomClass.mono τ.lin le))) :
    S.Rel S' f g := by
  refine .mk' (.eq ..) ?_
  intro a
  have h : a + d ≤ a + (d + q.val) := by gcongr
  let t := homOfLE (τ.monotone h)
  have := reg.mono_map t (by rw [← add_assoc,τ.add]; exact le_rfl)
  have : Mono ((Γ Y').map t) := inferInstanceAs (Mono ((sections I K).map (Y'.map t)))
  apply (cancel_mono ((Γ Y').map t)).mp
  rw [Category.assoc,Category.assoc,← S'.naturality h,
    ← F.map_comp_assoc,f.Γ.post,g.Γ.post]
  exact r.comm a _ le_rfl

end

abbrev Label (α β : Wrd I) :=
  ∀ ℓ : Nat.Primes, GQ → Matrix β.ι α.ι ℤ_[ℓ]

variable {p : Nat.Primes} {U : Tile p} {E : Cut Seam}
variable {α β : Wrd I} {M : Label α β} {ps qs : List (Cut T)} {d e : Cut T}

/-- Contact-compatible continuous palette away from p. -/
structure Ready (U : Tile p) (E : Cut Seam) (M : Label α β) : Prop where
  compact : E.val.Compact
  continuous : ∀ ℓ ≠ p, Continuous (M ℓ)
  compat : ∀ ℓ ≠ p, Compat U E (M ℓ)

def reduceAt (s : Tap) (M : Label α β) (g : GQ) : Mat s.sense α β :=
  (M s.p g).map (PadicInt.toZModPow s.sense.n)

lemma Ready.code (m : Ready U E M) (s : Tap) (ne : s.p ≠ p) : Code U E (reduceAt s M) := by
  refine ⟨m.compact,(IsLocallyConstant.iff_continuous _).mpr ?_,?_⟩
  · exact continuous_matrix fun i j => (PadicInt.continuous_toZModPow _).comp
      ((m.continuous _ ne).matrix_elem i j)
  · intro u v hu hv contact
    rw [reduceAt,reduceAt,m.compat _ ne u v hu hv contact]

abbrev shadow (s : Tap) ps (α : Wrd I) :=
  s.sense.slot α (test s ps)

/-- The palette can be displayed on this slot with this fee:
there is a single arithmetic arrow related to displaying sensor
arrows for all ℓ ≠ p and all powers. -/
def Sees (p : Nat.Primes) (E : Cut Seam) (M : Label α β) (h : Safe ps) (d : Cut T) : Prop :=
  ∃ f : Sat (slot ps α) (slot ps β) d.val, ∀ s : Tap, s.p ≠ p →
    ∃ g : Sat (shadow s ps α) (shadow s ps β) ((s.tw D).cut d).val,
      (h.txn s α).Rel (h.txn s β) f g ∧ Traces E (reduceAt s M) g

variable {h : Safe ps}

lemma Sees.mono (z : Sees p E M h d) (le : d ≤ e) : Sees p E M h e := by
  obtain ⟨f,hf⟩ := z
  refine ⟨f.relax le,fun s ne => ?_⟩
  obtain ⟨g,rel,tr⟩ := hf s ne
  have i := (s.tw D).cut.monotone' le
  exact ⟨_,rel.relax le i (.eq ..),tr.relax i⟩

lemma Sees.res (z : Sees p E M h d) (k : Safe qs) (j : S.Restr ps qs) :
    Sees p E M k d := by
  obtain ⟨f,hf⟩ := z
  refine ⟨f.descend ((k α).restr j) ((k β).restr j),fun s ne => ?_⟩
  obtain ⟨g,rel,tr⟩ := hf s ne
  exact ⟨_,(h α).rel_descend (h β) (k α) (k β) j s rel,tr.res (j s)⟩

private lemma cancel_trace (s : Tap) (c : E.val.Compact) (P : Cut Pole)
    {vs : List (Cut (STw s.p I))} (eq : vs = [edge s.p E])
    {g : Sat (s.sense.slot α vs) (s.sense.slot β vs) ((s.tw D).cut d).val}
    {le : ((s.tw D).cut d).val ≤ ((s.tw D).cut (d + fee P)).val}
    (tr : Traces E (reduceAt s M) (g.relax le)) :
    Traces E (reduceAt s M) g := by
  subst vs
  exact tr.cancel c ((s.tw D).cut d).prop le P (by rw [map_add,test_fee]; exact le_rfl)

private lemma vanish (m : Ready U E M) (a : Cut ℝ) (s : Tap) (ne : s.p ≠ p)
    (g : Sat (shadow s [band E] α) (shadow s [band E] β)
      ((s.tw D).cut (d + fee (U.pin a))).val)
    (tr : Traces E (reduceAt s M) g) :
    drop (impose E (U.pin a) s) g = 0 := by
  have i := impose E (U.pin a)
  apply (tr.res (i s)).vanish (m.code s ne) ne (hears s i) (hears_pin s E (U.pin a))
  rw [← test_fee]
  exact (s.tw D).cut.monotone' le_add_self

/-! The key division argument. -/

private lemma lower (q : Cut T) (k : Safe qs) (j : S.Restr ps qs) (list : qs = q::ps)
    (z : Sees p E M h (d+q)) (le : d ≤ d + q)
    (van : ∀ (s : Tap), s.p ≠ p →
      ∀ g : Sat (shadow s ps α) (shadow s ps β) ((s.tw D).cut (d+q)).val,
        Traces E (reduceAt s M) g → drop (j s) g = 0)
    (back : ∀ (s : Tap) (g : Sat (shadow s ps α) (shadow s ps β) ((s.tw D).cut d).val),
      Traces E (reduceAt s M) (g.relax ((s.tw D).cut.monotone' le)) → Traces E (reduceAt s M) g) :
    Sees p E M h d := by
  obtain ⟨f,hf⟩ := z
  have zero : f.descend ((k α).restr j) ((k β).restr j) = 0 := by
    -- Detect away from p to pass vanishing back to the arithmetic slot.
    have hit : Sonde.Hits (fun s : Tap => s.p ≠ p) := fun _ =>
      let ⟨ℓ,ne⟩ := exists_ne p
      ⟨ℓ,fun _ => ne⟩
    refine (k α).scan.ext_rel_hits (k β).scan hit (fun s ne => ?_)
    obtain ⟨g,rel,tr⟩ := hf s ne
    refine ⟨_,drop (j s) g,(h α).rel_descend (h β) (k α) (k β) j s rel,?_⟩
    rw [van s ne g tr]
    exact Txn.Rel.zero _ _ (.eq ..)
  -- Divide the arithmetic Sat and the sensor Sats; still compatible
  -- by regularity (`lower_rel`); `back` preserves the readings.
  obtain ⟨f',eq⟩ := divide le rfl (k β).reg list zero
  refine ⟨f',fun s ne => ?_⟩
  obtain ⟨g,rel,tr⟩ := hf s ne
  obtain ⟨g',eq'⟩ := divide ((s.tw D).cut.monotone' le) (map_add ..).symm
    (qs := test s qs) ((k β).regSense s) (congrArg (test s) list) (van s ne g tr)
  rw [← eq, ← eq'] at rel
  rw [← eq'] at tr
  have reg : QSlot.Reg (shadow s ps β) ((s.tw D).cut q) := by
    have v := (k β).regSense s
    rw [list] at v
    exact v.head
  exact ⟨g',lower_rel le reg rel,back s g' tr⟩

/-- Peel a sector fee from an arrow on the edge. -/
lemma Ready.peel (m : Ready U E M) (a : Cut ℝ)
    (z : Sees p E M (safe_edge m.compact) (d + fee (U.pin a))) :
    Sees p E M (safe_edge m.compact) d := by
  exact lower _ (safe_both m.compact (U.pin a)) (impose E (U.pin a)) rfl z le_self_add
    (vanish m a)
    (fun s _ => cancel_trace s m.compact (U.pin a)
      (by simp [test,Sonde.cuts,test_band]))

/-- Arithmetic display on the edge with some x-fee. -/
def Publicity (p : Nat.Primes) (E : Cut Seam) (M : Label α β) : Prop :=
  ∃ (h : Safe [band E]) (P : Cut Pole), Sees p E M h (fee P)

lemma Ready.far (m : Ready U E M) (z : Publicity p E M)
    (k : Safe qs) (j : S.Restr [band E] qs) :
    ∃ d, Far U d ∧ Sees p E M k d := by
  obtain ⟨_,P,z⟩ := z
  obtain ⟨Q,a,le,apart⟩ := U.split P
  have h := OrderHomClass.mono fee le
  rw [map_add] at h
  exact ⟨_,⟨Q,apart,rfl⟩,(m.peel a (z.mono h)).res k j⟩

/-! ## Reading a pairing -/

def Pairs (Z : Picture p) (M : Label 1 α) (N : Label α 1)
    (r : ∀ ℓ : Nat.Primes, ℤ_[ℓ]) : Prop :=
  ∀ ℓ ≠ p, ∀ u v : TimeAxis, 0 < Z.E.val u → 0 < Z.G.val v → Z.U.Contact u v →
    N ℓ v.g * M ℓ u.g = r ℓ • 1

section
variable {Z : Picture p} {M : Label 1 α} {N : Label α 1} {r : ∀ ℓ : Nat.Primes, ℤ_[ℓ]}

private lemma reduced (pair : Pairs Z M N r) (s : Tap) (ne : s.p ≠ p)
    (k : ℤ) (val : (k : ZMod (s.p.val ^ s.sense.n)) = PadicInt.toZModPow _ (r s.p))
    (u v : TimeAxis) (hu : 0 < Z.E.val u) (hv : 0 < Z.G.val v)
    (contact : Z.U.Contact u v) :
    reduceAt s N v.g * reduceAt s M u.g = k • 1 := by
  ext i j
  rw [reduceAt,reduceAt,← RingHom.map_matrix_mul, pair _ ne u v hu hv contact]
  cases i; cases j
  simp [val]

private lemma readout (m : Ready Z.U Z.E M) (n : Ready Z.U Z.G N)
    (pair : Pairs Z M N r)
    (zm : Publicity p Z.E M) (zn : Publicity p Z.G N)
    (h : Safe ps)
    (i : S.Restr [band Z.E] ps) (j : S.Restr [band Z.G] ps)
    (pin : ∀ s : Tap, s.sense.Killed (test s ps) (root s.p Z.U.point))
    (cal : ∀ d, Far Z.U d → ∀ f : Sat (slot ps 1) (slot ps 1) d.val,
      ∃ z : ℤ, ∀ (s : Tap) (k : ℤ) (e : Cut (STw s.p I)),
        (h.txn s 1).Rel (h.txn s 1) f (k • (Sat.id _).relax e.prop) →
        (z : ZMod (s.p.val ^ s.n)) = k) :
    ∃ z : ℤ, ∀ ℓ ≠ p, r ℓ = z := by
  obtain ⟨d,hd,f,hf⟩ := m.far zm h i
  obtain ⟨e,he,g,hg⟩ := n.far zn h j
  obtain ⟨z,hz⟩ := cal _ (hd.add he) (f.comp g)
  suffices val : ∀ s : Tap, s.p ≠ p → PadicInt.toZModPow s.n (r s.p) = z by
    refine ⟨z,fun ℓ ne => PadicInt.ext_of_toZModPow.mp (fun a => ?_)⟩
    rw [map_intCast]
    exact val (tap ℓ a) ne
  intro s ne
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective (PadicInt.toZModPow s.n (r s.p))
  let v := (s.tw D).cut d + (s.tw D).cut e
  refine hk.symm.trans (hz s k v ?_).symm
  obtain ⟨_,rel,tr⟩ := hf s ne
  obtain ⟨_,rel',tr'⟩ := hg s ne
  have eq := tr.pair tr' (m.code s ne) (n.code s ne) ne (hears s i) (hears s j)
    (pin s) ((Sense.Display.id.relax v.prop).zsmul k) (reduced pair s ne k hk)
  rw [← eq]
  exact rel.comp rel'

/-- Two arithmetically displayable, contact-compatible palettes
whose cross product reads r force r to come from a common integer. -/
theorem pairing (m : Ready Z.U Z.E M) (n : Ready Z.U Z.G N)
    (pair : Pairs Z M N r)
    (zm : Publicity p Z.E M) (zn : Publicity p Z.G N) :
    ∃ z : ℤ, ∀ ℓ ≠ p, r ℓ = z :=
  readout m n pair zm zn (safe_joint Z) (imposeE Z) (imposeG Z)
    (fun s => hears_pin s Z.E Z.U.point)
    (fun _ => calibrate Z)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace
