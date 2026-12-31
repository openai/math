module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Splice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Marks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bridge.Joint

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
open CategoryTheory Sites

open Display

variable {k : Type} [Field k]

section marks
variable {D E C : Display k}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Marks X D} {N : Marks Y C}

/-- Envelope and sandwich transfer jointly, invertibility along one dense leg. -/
lemma seam (L : DisplayMap D C) (R : DisplayMap E C)
    [IsSite C] [IsSite E] [IsDense R]
    (t : Pattern.Twist X Y)
    (surj : ∀ Z, (∃ V, L.obj V = Z) ∨ (∃ W, R.obj W = Z))
    (l : M.Law) (r : (N.restrict R).Fracs)
    (match_left : ∀ b, (N.ord b).restrict L = M.ord (b.twist t)) :
    N.Fracs where
  zero := (Eqn.view_bijective R.view).1 r.zero
  anti _ _ e := (Eqn.view_le_iff R.view).mp (r.anti e)
  add _ _ := (Eqn.view_bijective R.view).1 (r.add ..)
  patch _ := (Patch.view_bijective R.view).1 (r.patch _)
  inv {s a} hp := by
    rw [← Frac.view_isInvertible R.view]
    erw [Frac.view_frac,Frac.view_frac]
    exact r.inv hp
  sandwich Z b v h := by
    rcases surj Z with ⟨z,rfl⟩|⟨z,rfl⟩
    · change ∃ d ∈ ((N.ord b).restrict L).on z,
        ∀ x ∈ ((N.ord v).restrict L).on z, d ∣ x
      rw [match_left,match_left]
      exact l.sandwich z (h.twist t)
    · exact r.sandwich z h
  envelope {b Z x} h := by
    rcases surj Z with ⟨z,rfl⟩|⟨z,rfl⟩
    · change x ∈ ((N.ord b).restrict L).on z at h
      rw [match_left] at h
      obtain ⟨v,hv,hx⟩ := l.envelope h
      refine ⟨v.twist t.symm, ?_, ?_⟩
      · simpa using hv.twist t.symm
      · change x ∈ ((N.ord _).restrict L).on z
        rw [match_left, Pattern.symm_twist]; exact hx
    · exact r.envelope (T := z) h

/-- Lift marking data along the dense right leg. -/
def liftMarks (R : DisplayMap E C) [IsSite E] [IsSite C] [IsDense R]
    (P : Marks Y E) : Marks Y C :=
  ⟨fun b => (Eqn.viewIso R.view).symm (P.ord b)⟩

lemma liftMarks_ok (R : DisplayMap E C) [IsSite E] [IsSite C] [IsDense R]
    (P : Marks Y E) :
    (liftMarks R P).restrict R = P :=
  Marks.ext fun _ => (Eqn.viewIso R.view).apply_symm_apply _

end marks

open Forms Recovery Bridge HeckeLFunctions HeckeLFunctions.Lift

variable {G H : Ground}

section legs

private lemma restrict_id {D : Display k} {P : Type} (L : Orders D P) :
    L.restrict (.id D) = L :=
  congrArg (fun i => {L with ideal := i})
    (funext fun _ => funext fun _ => Frac.restrict_id _)

variable {D C : Display k} [IsSite D] [IsSite C]
variable [G.Places] [G.OrbitRules] [H.Places] [H.OrbitRules]
variable {M : Marks G.Pt D} {N : Marks H.Pt C}

omit [IsSite D] in
lemma notes_good (m : M.Fracs) (o : G.Retained) : (notes M o).Good :=
  letI : T2Space G.Pt := Ground.OrbitRules.t2
  letI : WeaklyLocallyCompactSpace G.Pt := ⟨fun x => ⟨_, Ground.OrbitRules.compact (G.place x),
    (Ground.OrbitRules.open_fiber _).mem_nhds rfl⟩⟩
  Orders.setup_good _ _ m.orders_law m.orders_gates

lemma leg_of [Points k] [Setup.HaveCalipers k]
    (L : DisplayMap D C) [IsDense L]
    (m : M.Fracs) (n : N.Fracs)
    (o : G.Retained) (p : H.Retained)
    (t : Pattern.Twist H.Pt G.Pt)
    (a : M.Across N (.id D) L t)
    (cell : ∀ v, t.regionOf (G.cell v) = H.cell v) :
    Leg L (notes M o) (notes N p) t.signedProfiles := by
  obtain ⟨i,hi⟩ := o.slot_matches_cell
  obtain ⟨j,hj⟩ := p.slot_matches_cell
  have ab := a.comparable m n
  have ba := a.symm.comparable n m
  have c := Setup.HaveCalipers.get (i.trans j.symm)
    (notes_good m o) (notes_good n p) ab ba (by
      intro d
      change (M.patch _).restrict (.id D) = (N.patch _).restrict L
      rw [hi,hj,Equiv.trans_apply,Equiv.apply_symm_apply,←cell]
      exact a.patch _)
  rw [restrict_id] at ab ba
  exact ⟨inferInstance,c.eq.symm,ab,ba⟩

end legs

variable {l : Type} [Field l]
variable {D : Display k} {E : Display l} [IsSite D] [IsSite E]
variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E}
variable {e : Retag k l} {w : UnaryWitness T S}

namespace Splice

variable (s : Splice e w)

abbrev rightHub : DisplayMap E s.hub := s.R.position

instance : IsDense s.rightHub :=
  inferInstanceAs (IsDense s.R.position)

/-- Working site for the joint comparison. -/
abbrev site := Image.site s.L.position (e.siteMap s.rightHub)

abbrev incl : DisplayMap s.site (e.site s.hub) := Image.incl _ _

abbrev left : DisplayMap D s.site := Image.left _ _

abbrev right : DisplayMap (e.site E) s.site := Image.right _ _

omit [IsSite D] [IsSite E] in
lemma moves (z : G.Z) :
    Moves s.left s.right (T z) (e.siteMap (S (w.motion z))) := by
  obtain ⟨v,h,j⟩ := s.jointly z
  exact Image.square _ _ _ _ (e.siteMap v) h (fun X => j ((e.visit E).obj X))

lemma through (I : s.site.Eqn) :
    (w.eqn (I.restrict s.left)).view (e.visit E) = I.restrict s.right := by
  obtain ⟨I,rfl⟩ := (Eqn.view_bijective s.incl.view).2 I
  obtain ⟨I,rfl⟩ := (Eqn.view_bijective (e.visit _)).2 I
  exact congrArg (fun J : E.Eqn => J.view (e.visit E)) (s.eqn I)

variable [G.Places] [H.Places] [G.OrbitRules] [H.OrbitRules]
variable {M : Marks G.Pt D} {N : Marks H.Pt E}
variable (r : Readback w M N)
open scoped CompactlySupported

abbrev twist : Pattern.Twist H.Pt G.Pt := Ground.ptPush r.pt r.factor r.pos

/-- Signed profile equivalence. -/
abbrev profiles := (twist r).signedProfiles

omit [IsSite D] [IsSite E] [H.OrbitRules] in
lemma profiles_apply (f x) :
    profiles r f (r.pt x) = r.factor (G.place x) * f x := by
  simp [profiles, twist, Pattern.Twist.signedProfiles_apply, Ground.ptPush]

omit [IsSite D] [IsSite E] [H.OrbitRules] in
lemma profiles_turn [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt] (z p) :
    profiles r (G.turn z p) = H.turn (w.motion z) (profiles r p) := by
  -- As in Recovery.Tone
  ext y
  obtain ⟨x, rfl⟩ := r.pt.surjective y
  rw [H.turn_apply, profiles_apply, G.turn_apply, ← r.equivariant, profiles_apply,
    r.scale_eq, ← (Ground.OrbitRules.place_eq x (z • x)).mpr ⟨z, rfl⟩, mul_left_comm]

def marks (N : Marks H.Pt E) : Marks H.Pt s.site :=
  liftMarks s.right (e.marks N)

omit [G.Places] [G.OrbitRules] [H.Places] [H.OrbitRules] in
lemma marks_right (N : Marks H.Pt E) :
    (s.marks N).restrict s.right = e.marks N :=
  liftMarks_ok ..

omit [H.OrbitRules] in
lemma marks_left :
    M.Across (s.marks N) (.id D) s.left (twist r) := by
  intro a
  change M.ord a = _
  apply w.eqn.injective
  apply (Eqn.view_bijective (e.visit E)).1
  dsimp only
  rw [s.through,show w.eqn (M.ord a) = N.ord (a.twist (twist r))
    from r.ord (Ground.ptPush_match ..)]
  rw [← Marks.restrict_ord,s.marks_right]; rfl

/-- Joint wire, including both profile-order comparisons. -/
theorem joint [Points k] [Setup.HaveCalipers k] [HaveComponent k] [HaveComponent l]
    (m : M.Fracs) (n : N.Fracs)
    (o : G.Retained) (p : H.Retained) :
    Joint s.left s.right (notes M o) (e.setup (notes N p)) (notes (s.marks N) p)
      (profiles r) := by
  have n' := e.marks_fracs _ n
  have j := s.marks_left r
  have h := seam s.left s.right (N := s.marks N) (twist r).symm
    (Image.cases _ _) m.toLaw (by rw [s.marks_right]; exact n') j.symm
  refine ⟨notes_good h p, ?_, ?_, Image.cases _ _⟩
  · apply leg_of _ m h _ _ _ j
    intro v
    refine SetLike.coe_injective (Set.ext (r.pt.surjective.forall.mpr ?_))
    intro x
    change G.place (r.pt.symm (r.pt x)) = v ↔ H.place (r.pt x) = v
    rw [r.pt.symm_apply_apply,r.place]
  · let t : Pattern.Twist H.Pt H.Pt := ⟨Homeomorph.refl _, fun _ => 1,continuous_const,
      fun _ => zero_lt_one⟩
    have e' : t.signedProfiles = .refl _ _ := by
      ext f y; exact one_mul _
    rw [← e', ← e.positioned_notes n]
    refine leg_of _ n' h _ _ _ ?_ (fun _ => rfl)
    intro b
    rw [show b.twist t = b from Pattern.ext' rfl fun _ => one_mul _,
      ← Marks.restrict_ord _ s.right,s.marks_right]; rfl

end Splice
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
