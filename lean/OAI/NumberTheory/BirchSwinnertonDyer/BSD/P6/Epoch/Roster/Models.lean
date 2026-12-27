module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Solar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Switch

/-!
# Bilateral modelling at a point

Prove identities of phases and static switches over one point by pulling to
the standard Trial and using detection. It is convenient to say a satellite
/models/ a phase, by the stencil for all high gated cuts. Then manipulate
algebraically, except that a raw restriction (possibly changing root)
should be crossed via a separate lemma to allow the fees of its satellite
to depend on the gates.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
namespace Roster
open Time P6.Phase

variable {k : Unit → Docking} {X Y : e.Roster hs .spark k} {x : ℝ}
variable {z z' : (hs.wx Trial.b.u).T} {w : (hs.wx Trial.b.u).Depth}

open Filter

abbrev trial (X : e.Roster hs .spark k) := X.pull Trial.change

abbrev Model (X : e.Roster hs .spark k) (z) := X.trial.Op X.trial Trial.p z

def Models (X : e.Roster hs .spark k) (m : X.Model z) (f : X.y ⟶ X.y) : Prop :=
  ∀ᶠ d' in atTop, ∀ᶠ d in atTop, ∀ᶠ t in atTop, ∃ (g : X.trial.Gate d t) (g' : X.trial.Gate d' t),
    Stencil Trial.p g g' m ((Trial.copy e s).map f)


lemma ample (X : e.Roster hs .spark k) (w) :
    ∀ᶠ d' in atTop, ∀ᶠ d in atTop, ∀ᶠ t in atTop,
      X.trial.Gate d t ∧ X.trial.Gate d' t ∧ d' ≤ d ∧ w ≤ X.trial.room d d' := by
  filter_upwards [eventually_ge_atTop X.trial.head] with d' hd'
  obtain ⟨d₀,h,h'⟩ := X.trial.room_more d' w
  filter_upwards [eventually_ge_atTop d₀] with d hd
  filter_upwards [eventually_ge_atTop (X.trial.override d), eventually_ge_atTop (X.trial.override d')]
    with t ht ht'
  exact ⟨X.trial.gate (hd'.trans (h.trans hd)) ht,X.trial.gate hd' ht',h.trans hd,
    h'.trans (room_mono hd le_rfl)⟩

variable {hx : x ∈ X.leaves} {F : Flavor Unit}

/-- A fee ready at Trial. -/
abbrev Priced (X : e.Roster hs .spark k) (hx : x ∈ X.leaves) (F : Flavor Unit) (w) :=
  X.trial.Tuned hx Trial.p w (F.reindex (fun _ => ()))


lemma Affordable.price {bi} (h : X.Affordable hx F bi) : ∃ w, X.Priced hx F w :=
  (h.pull Trial.change).tune Trial.p (fun _ => rfl)

lemma Affordable.often {bi} (h : X.Affordable hx F bi) : ∀ᶠ w in atTop, X.Priced hx F w :=
  let ⟨w,hw⟩ := h.price; (eventually_ge_atTop w).mono (fun _ => hw.more)


lemma Reprise.models {f} (h : X.Reprise hx F f) (v : X.Priced hx F w) :
    X.Models (note v) f :=
  (ample X w).mono fun _ a => a.mono fun _ b => b.mono fun _ ⟨g,g',_,hw⟩ =>
    ⟨g,g',h Trial.change Trial.p v g g' le_rfl hw⟩

namespace Models
variable {m : X.Model z} {f : X.y ⟶ X.y}

lemma id (X : e.Roster hs .spark k) : X.Models (.id _) (𝟙 _) := by
  refine (ample X 0).mono fun _ a => a.mono fun _ b => b.mono fun _ ⟨g,g',h,_⟩ =>
    ⟨g,g',?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact Stencil.id _ g g' h le_rfl


lemma pair {m' : X.Model z'} {f'} (h : X.Models m f) (h' : X.Models m' f') :
    ∀ᶠ d' in atTop, ∀ᶠ d in atTop, ∀ᶠ t in atTop, ∃ (g : X.trial.Gate d t) (g' : X.trial.Gate d' t),
      Stencil Trial.p g g' m ((Trial.copy e s).map f) ∧
      Stencil Trial.p g g' m' ((Trial.copy e s).map f') := by
  filter_upwards [h,h'] with d' a a'
  filter_upwards [a,a'] with d b b'
  filter_upwards [b,b'] with t ⟨g,g',c⟩ ⟨_,_,c'⟩ using ⟨g,g',c,c'⟩


lemma sub {m' : X.Model z} {f'} (h : X.Models m f) (h' : X.Models m' f') :
    X.Models (m-m') (f-f') := by
  refine (h.pair h').mono fun _ a => a.mono fun _ b => b.mono fun _ ⟨g,g',c,c'⟩ =>
    ⟨g,g',?_⟩
  rw [Functor.map_sub]
  exact c.sub c'

lemma comp {m' : X.Model z'} {f'} (h : X.Models m f) (h' : X.Models m' f') :
    X.Models (m.comp m') (f ≫ f') := by
  filter_upwards [h'] with d' a'
  obtain ⟨d₀,b',b⟩ := (a'.and h).exists
  filter_upwards [b] with d c
  filter_upwards [c,b'] with t ⟨g,g₀,u⟩ ⟨_,g',u'⟩
  refine ⟨g,g',?_⟩
  rw [Functor.map_comp]
  exact u.comp u'


lemma allows (t : ℝ) : (Trial.q e s).Allows t := fun h => (Bool.false_ne_true h.symm).elim

lemma time (h : X.Models m f) (t : ℝ) :
    X.Models (m.append ((Trial.q e s).base.timeSh _ (allows t).base)) (f ≫ X.y.time t) := by
  refine Filter.Eventually.mono h fun _ a => a.mono fun _ b => b.mono fun _ ⟨g,g',u⟩ =>
    ⟨g,g',?_⟩
  rw [Functor.map_comp]
  exact u.time (allows t)


lemma relax (h : X.Models m f) (l : z ≤ z') (l' : z' ≤ X.trial.arch w) :
    X.Models (m.relax l) f := by
  filter_upwards [h,ample X w] with d' a a'
  filter_upwards [a,a'] with d b b'
  filter_upwards [b,b'] with t ⟨g,g',c⟩ ⟨_,_,hd,r⟩
  exact ⟨g,g',c.relax l (room_paid rfl hd (l'.trans (arch_mono r)) le_rfl _)⟩

lemma relaxTo (h : X.Models m f) (l : z ≤ X.trial.arch w) :
    X.Models (m.relax l) f := h.relax l le_rfl


lemma sync {m' : X.Model z'} {f'} (h : X.Models m f) (h' : X.Models m' f') :
    ∃ d d' t, Trial.low ≤ d ∧ Trial.low ≤ d' ∧
      ∃ (g : X.trial.Gate d t) (g' : X.trial.Gate d' t),
      Spell Trial.p g g' m (Trial.cut d d' f) ∧ Spell Trial.p g g' m' (Trial.cut d d' f') :=
  let ⟨_,u,l⟩ := ((h.pair h').and (eventually_ge_atTop Trial.low)).exists
  let ⟨_,v,k⟩ := (u.and (eventually_ge_atTop Trial.low)).exists
  let ⟨_,g,g',w,w'⟩ := v.exists
  ⟨_,_,_,k,l,g,g',w.spell,w'.spell⟩


lemma uniq {m' : X.Model z} {f'} (h : X.Models m f) (h' : X.Models m' f') (eq : m = m') :
    f = f' := by
  subst m'
  obtain ⟨_,_,_,l,l',_,_,w,w'⟩ := h.sync h'
  exact Trial.detect l l' (w.unique w')



private lemma send {I T P : Type*} [Finite I] [LinearOrder I]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* P] [Preadditive P]
    {U : Sh I T (Obj P)} {a b : T} {v w : P} (F : P ⥤ P) [F.Additive]
    (r : RepAt U a v) (s : RepAt U b w) {d : T} (l : a+d ≤ b)
    {m n : Sat U U d} (eq : m.push (Obj.change F) = n.push (Obj.change F)) :
    F.map (r.send s (m.Γ.app _ _ l)) = F.map (r.send s (n.Γ.app _ _ l)) := by
  rw [← RepBy.viaPush_sat,← RepBy.viaPush_sat,eq]

private lemma project {m' : X.Model z} {d t d' t'} {g : X.trial.Gate d t} {g' : X.trial.Gate d' t'} {a b}
    (w : Spell Trial.p g g' m a) (w' : Spell Trial.p g g' m' b)
    (eq : m.push (Obj.change (Trial.q e s).base.project) =
          m'.push (Obj.change (Trial.q e s).base.project)) :
    (Trial.q e s).base.project.map a = (Trial.q e s).base.project.map b := by
  let F := (Trial.q e s).base.project
  have : Epi (F.map (X.trial.softPin Trial.p g)) := inferInstanceAs (Epi (X.trial.softPin Trial.p g))
  rw [← cancel_epi (F.map (X.trial.softPin Trial.p g)), ← F.map_comp, ← F.map_comp,
    w.square,w'.square,F.map_comp,F.map_comp]
  rw [send F _ _ _ eq]


lemma floor {m' : X.Model z} {f'} (h : X.Models m f) (h' : X.Models m' f')
    (eq : m.push (Obj.change (Trial.q e s).base.project) =
          m'.push (Obj.change (Trial.q e s).base.project)) :
    f.floor = f'.floor := by
  obtain ⟨_,_,_,l,l',g,g',w,w'⟩ := h.sync h'
  exact Trial.detect_floor l l' (project w w' eq)

lemma zero (X : e.Roster hs .spark k) (w) :
    X.Models (z := X.trial.arch w) 0 0 := by
  refine (ample X w).mono fun _ a => a.mono fun _ b => b.mono fun _ ⟨g,g',h,k⟩ =>
    ⟨g,g',?_⟩
  rw [Functor.map_zero]
  exact Stencil.zero _ g g' (room_paid rfl h (arch_mono k) le_rfl _)



end Models

/-- Moving a satellite through any pushed integral arrow. -/
def Central (m : X.Model z) (m' : Y.Model z) : Prop :=
  ∀ {d} (u : Sat X.trial.slot Y.trial.slot d),
    m.comp ((Trial.p.rail.paint hs).push u) =
      (((Trial.p.rail.paint hs).push u).comp m').relax (add_comm ..).le


lemma Models.cross (M : X.Move Y)
    {m : X.Model z} {m' : Y.Model z} (center : Central m m')
    {z''} {q : Y.Model z'} {r : Y.Model z''} {l : z'' ≤ z + z'}
    (merge : m'.comp q = r.relax l)
    {P Q R} (hp : X.Models m P) (hq : Y.Models q Q) (hr : Y.Models r R) :
    P ≫ M.raw ≫ Q = M.raw ≫ R := by
  rcases (Y.a ()).mask.eq_empty_or_nonempty with dead|live
  · exact (Y.good.dead hs (fun _ => dead)).eq_of_tgt _ _
  let N := M.pull Trial.change
  have way := N.leads (fun _ => live)

  -- Reserve depths and overrides
  obtain ⟨d₃,a,h₃⟩ := ((hq.pair hr).and (eventually_ge_atTop Trial.low)).exists
  obtain ⟨d₂,b⟩ := a.exists
  obtain ⟨dmin,w⟩ := way.adequate d₂
  obtain ⟨d₁,c,h₁⟩ := ((show ∀ᶠ _ in _, _ from hp).and (eventually_ge_atTop dmin)).exists
  obtain ⟨d₀,d,h₀,h₀'⟩ :=
    (c.and ((eventually_ge_atTop d₁).and (eventually_ge_atTop Trial.low))).exists
  obtain ⟨t,g₀,g₁,J⟩ := d.exists
  obtain ⟨umin,W⟩ := w t
  obtain ⟨u,⟨g₂,g₃,K,L⟩,hu⟩ := (b.and (eventually_ge_atTop umin)).exists

  have A := N.stencil g₁ g₂ (W d₁ u h₁ hu) (Trial.ok _)
  have H := J.comp A
  rw [center] at H
  have G := H.of_relax.comp K
  rw [Sat.assoc,merge,Sat.relax_comp_right,Category.assoc] at G

  -- Now both stencils see (raw ≫ r)
  refine Trial.detect h₀' h₃ ?_
  unfold Trial.cut
  simp only [Functor.map_comp]
  exact G.of_relax.of_relax.spell.unique ((A.comp L).pre g₀ h₀ le_rfl).spell


lemma Models.natural (M : X.Move Y)
    {m : X.Model z} {m' : Y.Model z} (center : Central m m')
    {P R} (hp : X.Models m P) (hr : Y.Models m' R) :
    P ≫ M.raw = M.raw ≫ R := by
  simpa only [Category.comp_id] using cross M center (Sat.comp_id _) hp (Models.id _) hr



lemma arch_same (eq : X.root = Y.root) (w) :
    X.trial.arch w = Y.trial.arch w :=
  congrArg (fun i => (hs.wx Trial.b.u).pole i _) (Subtype.ext eq)


lemma Reprise.natural (M : X.Move Y) (eq : X.root = Y.root)
    {hy : x ∈ Y.leaves} {bi bi'}
    (hx' : X.Affordable hx F bi) (hy' : Y.Affordable hy F bi')
    {f g} (hf : X.Reprise hx F f) (hg : Y.Reprise hy F g) :
    f ≫ M.raw = M.raw ≫ g := by
  obtain ⟨w,h,k⟩ := (hx'.often.and hy'.often).exists
  refine Models.natural M ?_ (hf.models h)
    ((hg.models k).relax (arch_same eq w).ge (arch_same eq w).le)
  intro d u
  rw [Sat.relax_comp_right,Sat.relax_relax]
  exact (Sat.relax_refl _).symm.trans
    (h.central k rfl (Subtype.ext eq) Y.trial.free _ _ _ _ u le_rfl _)

end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
