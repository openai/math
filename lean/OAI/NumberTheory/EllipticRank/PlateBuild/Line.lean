module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Ink

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}

/-- A small internal column list. -/
abbrev Line (A : Wire D) := (A.ix ⟶ᵢ keys letters).El

@[internal] def Rows {I : NSA.Obj} (S : HFinset I) := HFin (HFinset.card S)

@[internal] def rowList {I : NSA.Obj} (S : HFinset I) : Rows S ⟶ᵢ I :=
  ★(fun i => (S.equivFin.symm i).val)

lemma row_mem {I : NSA.Obj} (S : HFinset I) (i : Rows S) : rowList S i ∈ S := by
  standardize; exact (S.equivFin.symm i).prop

lemma row_onto {I : NSA.Obj} {S : HFinset I} {x} (hx : x ∈ S) :
    ∃ i : Rows S, rowList S i = x := by
  standardize with hx; exact ⟨S.equivFin ⟨x,hx⟩,by simp⟩

lemma rows_small {I : NSA.Obj} {S : HFinset I} (h : D.Light S) : D.Small (Rows S) :=
  small_hFin h.bound

/-- Small key set. -/
abbrev Rack (D) := {t : HFinset (keys letters) // Scale.Light D t}

/-- Indexing wire of the rack. -/
def span (t : Rack D) : Wire D := @Little.Wire.mk D (Rows t.val) (rows_small t.prop)

/-- Canonical line listing the rack. -/
abbrev line (t : Rack D) : Line (span t) := rowList t.val

@[legal] lemma legal_span : Legal (@span D) := by unfold span; legal
@[legal] lemma legal_line : Legal (@line D) := by unfold line; legal

/-- Budgeted expression at a wire. -/
abbrev Sigil (p : Plate h X) (A : Wire D) := {x : Expr (port A) // (budget p).Good x}
abbrev Safe (p : Plate h X) := {c : Claim letters // (budget p).Safe c}
/-- Budgeted guard. -/
abbrev File (p : Plate h X) := {g : Guard letters // (budget p).Ok g}

variable {A B R T : Wire D}

/-- Entry at a key. -/
def cell (x : Sigil p A) (i : A.ix) (j : Key letters) : D.Integer :=
  ⟨dot (x.val.row j.tag j.time j.store) i, small_dot.mp (x.prop.2 _ _ _) i⟩

@[legal] lemma legal_cell : Legal (@cell D G kx C h X p) := by unfold cell; legal

/-- Coefficient matrix on variables indexed by the line. -/
def form (l : Line R) (x : Sigil p A) : Arr R A :=
  ⟨fun i j => cell x i (l j), by legal⟩

@[legal] lemma legal_form : Legal (@form D G kx C h X p) := by unfold form; legal

/-- Interpretation: run the wire matrix on `X`. -/
abbrev scan (l : Line R) (x : Sigil p A) := run h X (form l x)

@[legal] lemma legal_scan : Legal (@scan D G kx C h X p) := by unfold scan; legal

def empty (p : Plate h X) (A : Wire D) : Sigil p A := ⟨0,(budget p).good_zero⟩

def less (x y : Sigil p A) : Sigil p A := ⟨x.val-y.val,x.prop.sub y.prop⟩

/-- Output transformation by wire arrow. -/
def via (f : Arr A B) (x : Sigil p A) : Sigil p B :=
  ⟨(route f).map x.val, x.prop.map _ fun _ _ => route_safe f _⟩

lemma form_apply (l : Line R) (x : Sigil p A) (i j) :
    (form l x i j : ℤˢ) = dot (x.val.row (Key.tag (l j)) (Key.time (l j)) (Key.store (l j))) i := rfl

lemma scan_empty (l : Line R) : scan l (empty p A) = 0 := by
  have : form l (empty p A) = 0 :=
    MatZ.eq_of_entries fun _ _ => Subtype.ext (by simp [form_apply,empty])
  rw [scan,this,run_zero]

lemma scan_less (l : Line R) (x y : Sigil p A) :
    scan l (less x y) = scan l x - scan l y := by
  have : form l (less x y) = form l x - form l y :=
    MatZ.eq_of_entries fun _ _ => Subtype.ext (by simp [form_apply,less]; exact dot_sub _ _ _)
  rw [scan,this,run_sub]

lemma scan_via (l : Line R) (f : Arr A B) (x : Sigil p A) :
    scan l (via f x) = (run h X f).comp (scan l x) := by
  have e : form l (via f x) = f.comp (form l x) := by
    have := D.small_hFinite A.ix
    refine MatZ.eq_of_entries fun i j => Integer.real_inj ?_
    unfold Integer.real
    rw [form_apply,←MatZ.raw_apply,raw_comp]
    simp only [via,Expr.row_map,route,mv_real,MatZ.raw_apply,form_apply]
  rw [scan,e,run_comp]

@[internal] def ci (c : Claim letters) := ix c.target

@[internal] def cr (c : Claim letters) : Sensor (tgt (ci c)) := ★(c.sensor)

@[internal] def cx (c : Claim letters) : Expr (tgt (ci c)) := ★(c.expr)

lemma parsed (c : Claim letters) : see (cr c) c.offset (cx c) = c := by standardize; rfl

lemma safe (c : Safe p) :
    Valid p (cr c.val) ∧ D.Mod c.val.offset ∧ (budget p).Good (cx c.val) :=
  ((budget p).safe_see ..).mp (by rw [parsed]; exact c.prop)

abbrev carrier (c : Safe p) : Wire D :=
  @Little.Wire.mk _ (ci c.val) (valid_small p (safe c).1)

/-- Read the expression of a safe claim. -/
abbrev parse (c : Safe p) : Sigil p (carrier c) := ⟨cx c.val,(safe c).2.2⟩

/-- Interpretation of a constraint: expression membership in a sensed cut. -/
def test (l : Line R) (c : Safe p) :=
  (scan l (parse c)).preimage (readValid p (carrier c) (cr c.val) (safe c).1)

lemma tight_test (l : Line R) (c : Safe p) : p.Tight (test l c) :=
  p.tight_preimage _ ((valid_iff p).mp (safe c).1).2

@[legal] lemma legal_carrier : Legal (@carrier D G kx C h X p) := by unfold carrier; legal
@[legal] lemma legal_parse : Legal (@parse D G kx C h X p) := by unfold parse; legal
@[legal] lemma legal_test : Legal (@test D G kx C h X p) := by unfold test; legal

lemma port_inj : Function.Injective (@port D) := by
  rintro ⟨a,_⟩ ⟨b,_⟩ e
  obtain rfl : a = b := tgt_inj e
  rfl

lemma test_eq (l : Line R) (c : Safe p) (x : Sigil p A)
    {r : Sensor (port A)} {d} (e : see r d x.val = c.val) :
    test l c = (scan l x).preimage (body p A r) := by
  have z : see r d x.val = see (cr c.val) c.val.offset (parse c).val :=
    e.trans (parsed c.val).symm
  obtain rfl : A = carrier c :=
    port_inj (by simpa only [Claim.target_see,carrier,port] using congrArg Claim.target z)
  obtain ⟨rfl,_,z'⟩ := Claim.injective z
  obtain rfl : x = parse c := Subtype.ext z'
  rfl

end OAI.NumberTheory.EllipticRank.PlateBuild
