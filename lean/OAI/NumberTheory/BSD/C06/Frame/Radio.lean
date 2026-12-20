module

public import OAI.NumberTheory.BSD.C06.Frame.Mass

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C06.Frame

class Publisher : Prop where
  broadcast {E : Geo} {R : RankStage} {σ : Type} [Countable σ]
      {A : R.C.Obj} {T : Tape E R σ A} :
    T.Strong → ∃ x, T.atoms.ReadingLaw x ∧ Represents T.state x.mass

variable {E : Geo} {R : RankStage} {σ τ : Type} {A B Z : R.C.Obj}
variable {T : Tape E R σ A} {U : Tape E R σ B} {V : Tape E R σ Z}
variable {f : A ⟶ₒ B} {g : B ⟶ₒ Z}

namespace Tape

def Maps (T : Tape E R σ A) (f : A ⟶ₒ B) (U : Tape E R σ B) : Prop :=
  ∀ i e, (T.profile i e).Maps f (U.profile i e)

/-- Maps profiles away from finitely many axes. -/
def Away (T : Tape E R σ A) (f : A ⟶ₒ B) (U : Tape E R σ B) : Prop :=
  ∃ s : Scope, ∀ i e, Disjoint e.scope s → (T.profile i e).Maps f (U.profile i e)

lemma maps_id (T : Tape E R σ A) : T.Maps A.id T :=
  by intro i e ι _ b r x hx; exact hx

lemma Maps.trans (h : T.Maps f U) (k : U.Maps g V) : T.Maps (g ∘ₒ f) V :=
  fun i e => Profile.Maps.trans (h i e) (k i e)

lemma Maps.away (h : T.Maps f U) : T.Away f U := ⟨∅,fun i e _ => h i e⟩

lemma Away.trans (h : T.Away f U) (k : U.Away g V) : T.Away (g ∘ₒ f) V := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  refine ⟨s ∪ t,fun i e d => ?_⟩
  obtain ⟨d₁,d₂⟩ := Finset.disjoint_union_right.mp d
  exact Profile.Maps.trans (hs i e d₁) (ht i e d₂)

lemma pull_maps (T : Tape E R σ B) (f : A ⟶ₒ B) : (T.pull f).Maps f T :=
  by intro i e ι _ b r; exact le_rfl

end Tape

class Station : Prop where
  natural {E : Geo} {R : RankStage} {σ : Type} [Countable σ]
      {A B : R.C.Obj} {T : Tape E R σ A} {U : Tape E R σ B}
      {x y} {f} :
    T.Realizes → U.Realizes → T.Away f U →
      T.atoms.ReadingLaw x → U.atoms.ReadingLaw y → x.Intertwines f y
  stable {E : Geo} {R : RankStage} {σ : Type}
      {A : R.C.Obj} {T : Tape E R σ A} {x} :
    T.Realizes → T.atoms.ReadingLaw x → ∀ s, T.Maps (x.proj s) T

theorem station [GoodCompact] [WProp] [Locality] [MarkAPI] [LexPSD] : Station where
  stable := Tape.Realizes.label_profile
  natural {E R σ} _ {A B T U x y f} t v h hx hy := by
    obtain ⟨s,h⟩ := h
    refine T.atoms.intertwines U.atoms t.rich hx hy s ?_
    rintro ι _ _ u _ k ⟨m,r,hm,hr,hk,rfl⟩ d
    obtain ⟨n,hn⟩ := v u
    obtain ⟨_,e⟩ := hm.extend hn rfl fun _ _ hi => h _ _ (d.mono_left (u.scope_sub hi))
    exact ⟨n.kernel r, ⟨n,r,hn,hr,hk,rfl⟩, Hom.map_le.mpr (e.kernel hr.toOk)⟩

lemma Tape.unique [Station] [Countable σ] (h : T.Realizes)
    {x y} (hx : T.atoms.ReadingLaw x) (hy : T.atoms.ReadingLaw y) : x = y := by
  refine Label.ext fun s hs => le_antisymm ?_ ?_
  · exact Hom.map_le.mp (Station.natural h h T.maps_id.away hx hy s hs)
  · exact Hom.map_le.mp (Station.natural h h T.maps_id.away hy hx s hs)

namespace Tape

/-- Restriction of letters. -/
def res (T : Tape E R σ A) (k : τ → σ) : Tape E R τ A where
  profile i := T.profile (k i)

variable {k : τ → σ}

lemma fits_res_iff {u : Pattern τ} {s} {m : Model E R s A} :
    (T.res k).Fits u m ↔ T.Fits (u.map k) m := by
  constructor
  · intro h e i hi
    obtain ⟨⟨a,j⟩,hj,eq⟩ := Pattern.mem_map.mp hi
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact h hj
  · intro h e i hi
    exact h (Pattern.mem_map.mpr ⟨_,hi,rfl⟩)

lemma Realizes.res (h : T.Realizes) (k : τ → σ) : (T.res k).Realizes := by
  intro u
  obtain ⟨m,hm⟩ := h (u.map k)
  exact ⟨m.cast (u.scope_map k),fits_res_iff.mpr (hm.cast _)⟩

lemma gen_res {ι} [Finite ι] {u} {S : Copy.Cuts ι A} {a}
    (h : (T.res k).atoms.Gen u S a) :
    T.atoms.Gen (u.map k) S (a.pre (Good.continuous_res k).measurable) := by
  induction h with
  | atom atom =>
    obtain ⟨m,r,hm,hr,hf,rfl⟩ := atom
    refine .atom ⟨m.cast (Pattern.scope_map ..).symm,r,
      (fits_res_iff.mp hm).cast _,by simpa, hf.pre k,(m.cast_kernel ..).symm⟩
  | bot => rw [Pattern.map_empty]; exact .bot
  | top => rw [Pattern.map_empty]; exact .top
  | meet _ _ d p q => rw [Pattern.map_union]; exact .meet p q (by simpa)
  | join _ _ d p q => rw [Pattern.map_union]; exact .join p q (by simpa)

lemma reading_res {x} (h : T.atoms.ReadingLaw x) (k : τ → σ) :
    (T.res k).atoms.ReadingLaw (x.map (·.res k)) := by
  intro _ _ _ _ _ g
  exact (h (gen_res g)).map

namespace Strong

variable [Countable σ] [Publisher]

/-- The frame label. -/
def label (h : T.Strong) : Label A.Cut (Good σ) := (Publisher.broadcast h).choose

lemma reading (h : T.Strong) : T.atoms.ReadingLaw h.label :=
  (Publisher.broadcast h).choose_spec.1

lemma represents (h : T.Strong) : Represents T.state h.label.mass :=
  (Publisher.broadcast h).choose_spec.2

variable [Station]

lemma label_eq (h : T.Strong) {x} (hx : T.atoms.ReadingLaw x) :
    h.label = x := unique h.realizes h.reading hx

lemma intertwines_away (t : T.Strong) (u : U.Strong) (h : T.Away f U) :
    t.label.Intertwines f u.label :=
  Station.natural t.realizes u.realizes h t.reading u.reading

lemma intertwines (t : T.Strong) (u : U.Strong) (h : T.Maps f U) :
    t.label.Intertwines f u.label := t.intertwines_away u h.away

lemma maps_proj (t : T.Strong) (s) : T.Maps (t.label.proj s) T :=
  Station.stable t.realizes t.reading s

lemma label_res [Countable τ] (t : T.Strong) (k : τ → σ)
    {P : Tape E R τ A} (p : P.Strong) (h : P = T.res k) :
    p.label = t.label.map (·.res k) :=
  p.label_eq (by rw [h]; exact reading_res t.reading k)

end Strong

/-! ## Eligibility for conditioning -/

open Copy

lemma Maps.sub {f' : A ⟶ₒ B} (h : T.Maps f U) (k : T.Maps f' U) :
    T.Maps (f - f') U := by
  intro i e ι _ b r x hx
  change arrow ι (f - f') x ∈ (U.profile i e).cut b r
  exact ((U.profile i e).cut b r).sub_mem (h i e b r hx) (k i e b r hx)

private lemma continuous_arrow (ι : Type) [Finite ι] :
    Continuous (fun j : A ⟶ₒ B => arrow ι j) := by
  have lip : LipschitzWith (Nat.card ι) (fun j : A ⟶ₒ B => arrow ι j) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Hom.dist_eq, Hom.dist_eq, Hom.rk_eq, Hom.rk_eq,
      show arrow ι x - arrow ι y = arrow ι (x-y) from rfl,
      range_arrow, len_dup, NNReal.coe_natCast]
    exact le_rfl
  exact lip.continuous

lemma isClosed_maps (T : Tape E R σ A) (U : Tape E R σ B) :
    IsClosed {f | T.Maps f U} := by
  simp only [Maps, Profile.Maps, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun e =>
    isClosed_iInter fun ι => isClosed_iInter fun _ =>
      isClosed_iInter fun b => isClosed_iInter fun r =>
        isClosed_le continuous_const ?_
  exact Hom.joint_continuous_comap.comp ((continuous_arrow ι).prodMk continuous_const)

/-- Eligibility w.r.t. a family of test endomorphisms.
Use with all away maps, or with one factor's away maps acting
on a tensor product. -/
def Accept (T : Tape E R σ A) (P : (A ⟶ₒ A) → Prop) (p : Cell A.Cut) : Prop :=
  T.Maps p.proj T ∧ ∀ h, P h → Commute h p.proj

lemma accept_closed (T : Tape E R σ A) (P) : Cell.Closed (T.Accept P) where
  top := by
    unfold Accept
    rw [Cell.proj_top]
    exact ⟨T.maps_id,fun _ _ => Commute.one_right _⟩
  compl hp := by
    unfold Accept
    rw [Cell.proj_compl]
    exact ⟨T.maps_id.sub hp.1,fun _ h => (Commute.one_right _).sub_right (hp.2 _ h)⟩
  meet c hp hq := by
    unfold Accept
    rw [c.proj_meet]
    exact ⟨hq.1.trans hp.1,fun _ h => (hp.2 _ h).mul_right (hq.2 _ h)⟩
  isClosed := by
    unfold Accept
    refine ((isClosed_maps T T).preimage Cell.continuous_proj).inter ?_
    change IsClosed {p : Cell A.Cut | ∀ h, P h → Commute h p.proj}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.mul Cell.continuous_proj)
        (Cell.continuous_proj.mul continuous_const)

abbrev Eligible (T : Tape E R σ A) := T.Accept (fun h => T.Away h T)

variable [Publisher] [Countable σ] [Station]

lemma Strong.eligible (h : T.Strong) : h.label.All T.Eligible :=
  fun s => ⟨h.maps_proj s,fun _ k => (h.intertwines_away h k).square s⟩

lemma Strong.comm (h : T.Strong) {p : Cell A.Cut} (k : T.Maps p.proj T) :
    h.label.All (·.Comm p) :=
  fun s => Cell.comm_iff_commute.mpr ((h.intertwines h k).square s).symm

end Tape
end OAI.NumberTheory.BSD.C06.Frame
