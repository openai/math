module

public import OAI.NumberTheory.BSD.C06.Frame.Push
public import OAI.NumberTheory.BSD.C06.XP.BoxDefs
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C06.XP.OneSlot
import OAI.NumberTheory.BSD.C06.Poly.EulerSplit
import OAI.NumberTheory.BSD.Prob.Label.Stage
import OAI.NumberTheory.BSD.C06.Split.CellAction

noncomputable section
@[expose] public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C06.Frame

variable {E : Geo} {R : RankStage} {A B A' B' : R.C.Obj} {s t z : Scope}

/-- Box of two models on disjoint scopes. -/
structure Box (m : Model E R s A) (n : Model E R t B) (b : Model E R z (A ⊗ₒ B)) :
    Prop where
  xp : Nonempty (LexMod.IsBox₂ m.lex n.lex b.lex)
  split : EP.Split s t b.euler m.euler n.euler
  left {e : Edge} : e.scope ⊆ s → b.profile e = (m.profile e).left B
  right {e : Edge} : e.scope ⊆ t → b.profile e = (n.profile e).right A

class BoxLaw : Prop where
  make {E : Geo} {R : RankStage} {A B : R.C.Obj} {s t z}
      (m : Model E R s A) (n : Model E R t B) :
    Disjoint s t → z = s ∪ t → ∃ b : Model E R z (A ⊗ₒ B), Box m n b

namespace Tape
variable {σ τ : Type} {u v : Pattern σ}

lemma Diagonal.box {m : Model E R u.scope A} {n : Model E R v.scope B}
    {b : Model E R (u ∪ v).scope (A ⊗ₒ B)}
    (h : Diagonal u m) (k : Diagonal v n) (d : Disjoint u.scope v.scope)
    (x : Box m n b) :
    Diagonal (u ∪ v) b := by
  intro r
  have eq : diagW (u ∪ v).scope r = diagW u.scope r + diagW v.scope r := by
    rw [Pattern.scope_union d, diagW_union d]
  rw [eq,x.split (diagW_in ..) (diagW_in ..),h,k,diagVal_union d,
      TensorVol.vol_tens,mul_mul_mul_comm]

lemma pair_models [BoxLaw] (m : Model E R u.scope A) (n : Model E R v.scope B)
    (h : Diagonal u m) (k : Diagonal v n) (d : Disjoint u.scope v.scope) :
    ∃ b : Model E R (u ∪ v).scope (A ⊗ₒ B), Diagonal (u ∪ v) b ∧ Box m n b := by
  obtain ⟨b,x⟩ := BoxLaw.make m n d (Pattern.scope_union d)
  exact ⟨b,h.box k d x,x⟩

def mix (T : Tape E R σ A) (U : Tape E R σ B) (k : σ → Bool) :
    Tape E R σ (A ⊗ₒ B) where
  profile i e := cond (k i) ((U.profile i e).right A) ((T.profile i e).left B)

section
variable {T : Tape E R σ A} {U : Tape E R σ B}
variable {T' : Tape E R σ A'} {U' : Tape E R σ B'}
variable {f : A ⟶ₒ A'} {g : B ⟶ₒ B'}

lemma Symmetric.res (h : T.Symmetric) (k : τ → σ) : (T.res k).Symmetric := by
  intro w r hr
  obtain ⟨a,m,s,H⟩ := h (w.map k) r (by simpa)
  exact ⟨a, fun _ _ hi => m (Pattern.mem_map.mpr ⟨_,hi,rfl⟩), s, fun i => H (k i)⟩

lemma Strong.res (h : T.Strong) (k : τ → σ) : (T.res k).Strong where
  symmetric := h.symmetric.res k
  diag w := by
    obtain ⟨m,hm,d⟩ := h.diag (w.map k)
    refine ⟨_, fits_res_iff.mpr (hm.cast (w.scope_map k)), fun r => ?_⟩
    rw [Model.cast_euler]
    simpa only [Pattern.scope_map, diagVal_map] using d r

lemma Away.res (h : T.Away f T') (k : τ → σ) : (T.res k).Away f (T'.res k) :=
  h.imp fun _ H i => H (k i)

lemma Maps.res (h : T.Maps f T') (k : τ → σ) : (T.res k).Maps f (T'.res k) := fun i => h (k i)

variable (k : σ → Bool)

lemma mix_profile (i e) :
    (T.mix U k).profile i e = cond (k i) ((U.profile i e).right A) ((T.profile i e).left B) :=
  rfl

private lemma mix_maps {i e}
    (h : (T.profile i e).Maps f (T'.profile i e))
    (h' : (U.profile i e).Maps g (U'.profile i e)) :
    ((T.mix U k).profile i e).Maps (f ⊗ₕ g) ((T'.mix U' k).profile i e) := by
  rw [mix_profile, mix_profile]
  cases k i
  · exact Profile.Maps.left h g
  · exact Profile.Maps.right h' f

lemma Maps.mix (h : T.Maps f T') (h' : U.Maps g U') :
    (T.mix U k).Maps (f ⊗ₕ g) (T'.mix U' k) :=
  fun i e => mix_maps k (h i e) (h' i e)

lemma Away.mix (h : T.Away f T') (h' : U.Away g U') :
    (T.mix U k).Away (f ⊗ₕ g) (T'.mix U' k) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,h'⟩ := h'
  refine ⟨s ∪ t,fun i e d => ?_⟩
  obtain ⟨a,b⟩ := Finset.disjoint_union_right.mp d
  exact mix_maps k (h i e a) (h' i e b)

private lemma mix_matches {i e e'} {a : A ≅ₒ A} {b : B ≅ₒ B}
    (h : (T.profile i e).Matches a.hom (T.profile i e'))
    (h' : (U.profile i e).Matches b.hom (U.profile i e')) :
    ((T.mix U k).profile i e).Matches (a.tens b).hom ((T.mix U k).profile i e') := by
  rw [mix_profile, mix_profile]
  cases k i
  · exact h.left b
  · exact h'.right a

lemma Symmetric.mix (h : T.Symmetric) (h' : U.Symmetric) :
    (T.mix U k).Symmetric := by
  intro u r hr
  obtain ⟨a,m,s,hs⟩ := h u r hr
  obtain ⟨b,n,t,ht⟩ := h' u r hr
  refine ⟨a.tens b, fun _ _ hi => mix_matches k (m hi) (n hi), s ∪ t, fun i e d => ?_⟩
  obtain ⟨d₁,d₂⟩ := Finset.disjoint_union_right.mp d
  exact mix_matches k (hs i e d₁) (ht i e d₂)

lemma Fits.mix {m : Model E R s A} {n : Model E R t B} {p : Model E R z (A ⊗ₒ B)}
    (h : T.Fits u m) (h' : U.Fits v n)
    (l : ∀ ⦃e i⦄, (e,i) ∈ u → k i = false)
    (r : ∀ ⦃e i⦄, (e,i) ∈ v → k i = true)
    (hs : u.scope = s) (ht : v.scope = t) (d : Disjoint u.scope v.scope)
    (x : Box m n p) :
    (T.mix U k).Fits (u ∪ v) p := by
  subst s; subst t
  intro e i hi
  rw [mix_profile]
  rcases (Pattern.mem_union d).mp hi with hl|hr
  · rw [l hl,x.left (u.scope_sub hl),h hl]; rfl
  · rw [r hr,x.right (v.scope_sub hr),h' hr]; rfl

private lemma partition (w : Pattern σ) :
    ∃ u v : Pattern σ, u ∪ v = w ∧ Disjoint u.scope v.scope ∧
      (∀ ⦃e i⦄, (e,i) ∈ u → k i = false) ∧
      (∀ ⦃e i⦄, (e,i) ∈ v → k i = true) := by
  have le := w.filter_le (fun a => k a.2 = false)
  refine ⟨_,_,Pattern.union_sdiff le,Pattern.disjoint_sdiff le,
    fun _ _ hi => (Pattern.mem_filter.mp hi).2,?_⟩
  intro e i hi
  obtain ⟨a,b⟩ := Pattern.mem_sdiff.mp hi
  exact Bool.eq_true_of_not_eq_false fun h => b (Pattern.mem_filter.mpr ⟨a,h⟩)

lemma Strong.mix [BoxLaw] (h : T.Strong) (h' : U.Strong) :
    (T.mix U k).Strong where
  symmetric := h.symmetric.mix k h'.symmetric
  diag w := by
    obtain ⟨u,v,rfl,d,l,r⟩ := partition k w
    obtain ⟨m,hm,dm⟩ := h.diag u
    obtain ⟨n,hn,dn⟩ := h'.diag v
    obtain ⟨p,dp,x⟩ := pair_models m n dm dn d
    exact ⟨p,hm.mix k hn l r rfl rfl d x,dp⟩

end

def pair (T : Tape E R Unit A) : Tape E R Bool (A ⊗ₒ A) :=
  (T.res (fun _ => ())).mix (T.res (fun _ => ())) id

def triple (T : Tape E R Unit A) : Tape E R (Fin 3) ((A ⊗ₒ A) ⊗ₒ A) :=
  (T.pair.res (· == 1)).mix (T.res (fun _ => ())) (· == 2)

variable {T : Tape E R Unit A} {V : Tape E R Unit B} {f : A ⟶ₒ B}

lemma Strong.pair [BoxLaw] (h : T.Strong) : T.pair.Strong :=
  (h.res _).mix _ (h.res _)

lemma Strong.triple [BoxLaw] (h : T.Strong) : T.triple.Strong :=
  (h.pair.res _).mix _ (h.res _)

lemma Maps.pair (h : T.Maps f V) : T.pair.Maps (f ⊗ₕ f) V.pair :=
  (h.res _).mix _ (h.res _)

lemma Away.pair {g} (h : T.Away f V) (k : T.Away g V) :
    T.pair.Away (f ⊗ₕ g) V.pair :=
  (h.res _).mix _ (k.res _)

lemma push_pair {S : RankStage} {F : AddFun R.C S.C} [F.Monoidal] [F.RExact]
    {X} (l : F.Link A X) (T : Tape E R Unit A) :
    T.pair.push (l.tens l) = (T.push l).pair := by
  apply Tape.ext
  funext i e
  cases i
  · exact Profile.push_left (T.profile () e) l l
  · exact Profile.push_right (T.profile () e) l l

namespace Strong

variable [Publisher] [PushLaw] [BoxLaw]

lemma unary_left (t : T.Strong) :
    t.label.left A = t.pair.label.map (fun g => g.res fun _ => false) :=
  t.label_left_slot t.pair rfl

lemma unary_right (t : T.Strong) :
    t.label.right A = t.pair.label.map (fun g => g.res fun _ => true) :=
  t.label_right_slot t.pair rfl

lemma pair12 (t : T.Strong) :
    t.pair.label.edge12 A = t.triple.label.map (fun g => g.res fun b => cond b 1 0) := by
  apply t.pair.label_left_slot t.triple
  apply Tape.ext
  funext i e
  cases i <;> rfl

variable [Station] [EP.EulerAPI] [MarkAPI]

lemma pair23 (t : T.Strong) :
    t.pair.label.edge23 A = t.triple.label.map (fun g => g.res fun b => cond b 2 1) := by
  let k : Bool → Fin 3 := fun b => cond b 2 1
  have h : (T.triple.res k).Maps (A.assoc A A).hom (T.pair.right A) := by
    intro i e
    cases i
    · exact Profile.maps_assoc_mid A (T.profile () e) A
    · exact Profile.maps_assoc_last A A (T.profile () e)
  have j := (t.triple.res k).intertwines (t.pair.right A) h
  rw [t.triple.label_res k (t.triple.res k) rfl, t.pair.label_right] at j
  unfold Label.edge23 Label.iso
  exact (j.iso_symm.push_epi (A.assoc A A).symm.surjective).eq_push'.symm

lemma pair13 (t : T.Strong) :
    t.pair.label.edge13 A = t.triple.label.map (fun g => g.res fun b => cond b 2 0) := by
  let k : Bool → Fin 3 := fun b => cond b 2 1
  let l : Bool → Fin 3 := fun b => cond b 2 0
  let a := (A.braid A).tens (.refl A)
  have h : (T.triple.res k).Maps a.hom (T.triple.res l) := by
    intro i e
    cases i
    · exact Profile.Maps.left (Profile.maps_braid_right A (T.profile () e)) A.id
    · exact Profile.maps_right (T.profile () e) (A.braid A).hom
  have j := (t.triple.res k).intertwines (t.triple.res l) h
  rw [t.triple.label_res k (t.triple.res k) rfl,
    t.triple.label_res l (t.triple.res l) rfl] at j
  rw [Label.edge13, t.pair23]
  exact (j.push_epi a.surjective).eq_push'.symm

end Strong

/-! ## Relative eligibility on a pair -/

/-- Relative to first factor of pair. -/
def AcceptFirst (T : Tape E R Unit A) : Cell (A ⊗ₒ A).Cut → Prop :=
  (T.left A).Accept fun j => ∃ h, T.Away h T ∧ j = h ⊗ₕ A.id

lemma acceptFirst_closed (T : Tape E R Unit A) : Cell.Closed T.AcceptFirst :=
  (T.left A).accept_closed _

lemma Strong.acceptFirst [Publisher] [Station] [BoxLaw] (t : T.Strong) :
    t.pair.label.All T.AcceptFirst := by
  intro s
  have e := t.pair.eligible s
  refine ⟨fun _ b => e.1 false b, ?_⟩
  rintro _ ⟨h,k,rfl⟩
  exact e.2 _ (k.pair T.maps_id.away)

lemma acceptFirst_right (T : Tape E R Unit A) (p : Cell A.Cut) :
    T.AcceptFirst (p.right A) := by
  unfold AcceptFirst Accept
  rw [Cell.proj_right]
  refine ⟨fun i e => Profile.maps_left (T.profile i e) p.proj, ?_⟩
  rintro _ ⟨h,_,rfl⟩
  change _ ∘ₒ _ = _ ∘ₒ _
  simp

lemma AcceptFirst.reflect (vol : 0 < A.vol) {p : Cell A.Cut}
    (e : T.AcceptFirst (p.left A)) : T.Eligible p := by
  have := A.scales_tensRight.faithful vol.ne'
  unfold AcceptFirst Accept at e
  rw [Cell.proj_left] at e
  refine ⟨Tape.reflects_maps (A.tensRight.root_rel_map _) e.1, fun h k => ?_⟩
  apply A.tensRight.injective_map
  change A.tensRight.map (_ ∘ₒ _) = A.tensRight.map (_ ∘ₒ _)
  rw [AddFun.map_comp, AddFun.map_comp]
  exact e.2 (h ⊗ₕ A.id) ⟨h,k,rfl⟩

lemma Strong.condition_pair [Publisher] [Station] [SliceLaw] [BoxLaw]
    (t : T.Strong) {p : Cell A.Cut} (e : T.Eligible p) :
    t.pair.label.Preserves (p.yes ⊗ₛ p.yes) ∧
    t.pair.label.massOn (p.yes ⊗ₛ p.yes) = (t.slice e).pair.label.mass := by
  have j := (t.slice e).pair.intertwines t.pair (T.maps_slice p).pair
  have i := p.yes.incl_injective
  exact ⟨j.preserves_range, (j.mass_mono (Hom.tens_injective i i)).symm⟩

end Tape
end OAI.NumberTheory.BSD.C06.Frame

end

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C06.Frame

/-! ## Constructing boxes -/

section
variable {E : Geo} {R : RankStage} {s t z : Scope} {A B : R.C.Obj}
  {m : Model E R s A} {n : Model E R t B} {b : Model E R z (A ⊗ₒ B)}

private lemma sum_dflt (h : FParts₂ s t z) : dflt z = dflt s + dflt t := by
  rw [← h.union]
  exact dflt_union h.disj

private lemma relLeft {M N P P' : R.C.Obj} {M' : R.C.Obj}
    (p : A ≅ₒ M) (q : B ≅ₒ N) (o : A ⊗ₒ B ≅ₒ P)
    (u : P ≅ₒ M ⊗ₒ N) (v : P' ≅ₒ M' ⊗ₒ N)
    {ι : Type} {f : ι → M ⟶ₒ M'} {g : ι → P ⟶ₒ P'}
    (point : o = (p.tens q).trans u.symm)
    (nat : ∀ i, v.hom ∘ₒ g i = (f i ⊗ₕ N.id) ∘ₒ u.hom) :
    ∃ l : B.tensRight.Link M P, ∃ r : B.tensRight.Link M' P',
      (B.tensRight.root A).relHom l p.hom o.hom ∧ ∀ i, l.relHom r (f i) (g i) := by
  refine ⟨⟨((Iso.refl M).tens q).trans u.symm⟩, ⟨((Iso.refl M').tens q).trans v.symm⟩, ?_, fun i => ?_⟩
  · rw [AddFun.Link.relHom_iff, point]
    change (u.symm.hom ∘ₒ (M.id ⊗ₕ q.hom)) ∘ₒ (p.hom ⊗ₕ B.id) =
      (u.symm.hom ∘ₒ (p.hom ⊗ₕ q.hom)) ∘ₒ Obj.id _
    simp [Hom.assoc]
  · rw [AddFun.Link.relHom_iff]
    apply (Hom.cancel_left v.injective).mp
    rw [← Hom.assoc _ (g i), nat]
    change v.hom ∘ₒ (v.symm.hom ∘ₒ (M'.id ⊗ₕ q.hom)) ∘ₒ (f i ⊗ₕ B.id) =
      ((f i ⊗ₕ N.id) ∘ₒ u.hom) ∘ₒ (u.symm.hom ∘ₒ (M.id ⊗ₕ q.hom))
    simp [Hom.assoc]
    rw [← Hom.assoc v.hom, ← Hom.assoc u.hom]
    simp

private lemma relRight {M N P P' : R.C.Obj} {M' : R.C.Obj}
    (p : A ≅ₒ M) (q : B ≅ₒ N) (o : B ⊗ₒ A ≅ₒ P)
    (u : P ≅ₒ N ⊗ₒ M) (v : P' ≅ₒ N ⊗ₒ M')
    {ι : Type} {f : ι → M ⟶ₒ M'} {g : ι → P ⟶ₒ P'}
    (point : o = (q.tens p).trans u.symm)
    (nat : ∀ i, v.hom ∘ₒ g i = (N.id ⊗ₕ f i) ∘ₒ u.hom) :
    ∃ l : B.tensLeft.Link M P, ∃ r : B.tensLeft.Link M' P',
      (B.tensLeft.root A).relHom l p.hom o.hom ∧ ∀ i, l.relHom r (f i) (g i) := by
  refine ⟨⟨(q.tens (Iso.refl M)).trans u.symm⟩, ⟨(q.tens (Iso.refl M')).trans v.symm⟩, ?_, fun i => ?_⟩
  · rw [AddFun.Link.relHom_iff, point]
    change (u.symm.hom ∘ₒ (q.hom ⊗ₕ M.id)) ∘ₒ (B.id ⊗ₕ p.hom) =
      (u.symm.hom ∘ₒ (q.hom ⊗ₕ p.hom)) ∘ₒ Obj.id _
    simp [Hom.assoc]
  · rw [AddFun.Link.relHom_iff]
    apply (Hom.cancel_left v.injective).mp
    rw [← Hom.assoc _ (g i), nat]
    change v.hom ∘ₒ (v.symm.hom ∘ₒ (q.hom ⊗ₕ M'.id)) ∘ₒ (B.id ⊗ₕ f i) =
      ((N.id ⊗ₕ f i) ∘ₒ u.hom) ∘ₒ (u.symm.hom ∘ₒ (q.hom ⊗ₕ M.id))
    simp [Hom.assoc]
    rw [← Hom.assoc v.hom, ← Hom.assoc u.hom]
    simp

variable [AG.EncodeAPI] [AG.stage.GradeAPI] [MarkAPI]

private lemma box_of_point [EP.EulerAPI] (h : FParts₂ s t z)
    (x : LexMod.IsBox₂ m.lex n.lex b.lex)
    (point : b.point = (m.point.tens n.point).trans (x.splitTo h _ _ _
      (dflt_valid m.ad).gin (dflt_valid n.ad).gin (sum_dflt h)).symm) :
    Box m n b := by
  have dm := dflt_valid m.ad
  have dn := dflt_valid n.ad
  refine ⟨⟨x⟩,x.volEuler h (m.good dm).hasGood (n.good dn).hasGood
    (b.good (dflt_valid b.ad)).hasGood, ?_, ?_⟩
  · intro e he
    apply Model.profile_rel
    intro I _ r hr
    have c : dflt z + r.D = dflt s + r.D + dflt t := by rw [sum_dflt h, add_right_comm]
    have d := (dm.add (hr.inc.mono he)).gin
    obtain ⟨_,_,p,j⟩ := relLeft m.point n.point b.point _
      (x.splitTo h _ _ _ d dn.gin c)
      (f := fun i => m.lex.act _ _ (r.a i))
      (g := fun i => b.lex.act _ _ (r.a i))
      point (fun i => x.splitTo_naturality_left h _ _ _ _ _
        dm.gin d dn.gin (sum_dflt h) c _ (by simpa using hr.mem i))
    exact Model.kernel_rel r p j
  · intro e he
    apply Model.profile_rel
    intro I _ r hr
    have c : dflt z + r.D = dflt s + (dflt t + r.D) := by rw [sum_dflt h, add_assoc]
    have d := (dn.add (hr.inc.mono he)).gin
    obtain ⟨_,_,p,j⟩ := relRight n.point m.point b.point _
      (x.splitTo h _ _ _ dm.gin d c)
      (f := fun i => n.lex.act _ _ (r.a i))
      (g := fun i => b.lex.act _ _ (r.a i))
      point (fun i => x.splitTo_naturality_right h _ _ _ _ _
        dm.gin dn.gin d (sum_dflt h) c _ (by simpa using hr.mem i))
    exact Model.kernel_rel r p j

end

public theorem boxLaw [AG.EncodeAPI] [AG.stage.GradeAPI] [MarkAPI]
    [EP.EulerAPI] [LexMod.XPAPI] [LexMod.XPStageAPI] [LexSiteAPI] [AG.stage.PDDAPI] :
    BoxLaw where
  make {E R A B s t z} m n d e := by
    have h : FParts₂ s t z := ⟨d,e.symm⟩
    let x := (h.canBox R.k m.lin n.lin (fun _ => Obj.flat _) (fun _ => Obj.flat _)).isBox
    have ad : AllDiv z := by
      rw [e]
      exact fun _ hi => (Finset.mem_union.mp hi).elim (fun i => m.ad i) (fun i => n.ad i)
    exact ⟨⟨_,ad,x.goodPD h m.pd n.pd,x.isLinear_left (h.boxOK E) m.lin,
        (m.point.tens n.point).trans (x.splitTo h _ _ _ (dflt_valid m.ad).gin
          (dflt_valid n.ad).gin (sum_dflt h)).symm⟩,box_of_point h x rfl⟩

end OAI.NumberTheory.BSD.C06.Frame
