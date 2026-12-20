module

public import OAI.NumberTheory.BSD.C04.E.Jet
public import OAI.NumberTheory.BSD.C04.Additivity.Down
public import OAI.NumberTheory.BSD.C04.AgeBound
public import OAI.NumberTheory.BSD.C04.B.Complete.Contact
public import OAI.NumberTheory.BSD.C04.D.Cost
public import OAI.NumberTheory.BSD.C04.Down.Grid

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

def C04.jetBound (C : ℝ) (E : Geo) : ℝ := max (max C (AG.jetCost E)) 0

lemma C04.jetBound_nonneg (C : ℝ) (E : Geo) : 0 ≤ jetBound C E := le_max_right ..

namespace C02.Hub
open C04

def vdown {C s K} (H : Hub C s K) (E : Geo) {X} {ι : Type} [Fintype ι]
    {a : ι → ℝ} (l : Layout X a) (w : ℝ) (B : Box) (c : Tint) (P : ι → Pt) :
    DownRep B.h a (H.T X w).Cut :=
  H.down l w B c (l.jet E K P)

class VDownAPI : Prop where
  vdown_repr' {C s K} (H : Hub C s K) {E : Geo}
      {X} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
      {w} {B : Box} {c : Tint} {P : ι → Pt} (hw : B.m ≤ w) (hc : c.F ≤ K)
      (hP : ∀ i, P i ∈ Defined E K.field)
      {F : NF} (hF : ∀ i, P i ∈ Defined E F.field) (p : Nat.Primes) (d) :
    H.Represents B c ((H.vdown E l w B c P).cut d) (l.ann (l.jet E F P p) d)

  vdown_top {C s K} (H : Hub C s K) {E : Geo}
      {X} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
      {w} {B : Box} {c : Tint} {P : ι → Pt} (hw : B.m ≤ w) (hc : c.F ≤ K)
      (hP : ∀ i, P i ∈ Defined E K.field) :
    (H.vdown E l w B c P).cut ⊤ = H.cell X w B c

  vdown_select {C s K} (H : Hub C s K) {E : Geo}
      {X} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
      {w} {B : Box} {c : Tint} {P : ι → Pt} (hw : B.m ≤ w) (hc : c.F ≤ K)
      (hP : ∀ i, P i ∈ Defined E K.field)
      {κ : Type} [Fintype κ] (e : κ ↪ ι) :
    H.vdown E (l.select e) w B c (P ∘ e) = (H.vdown E l w B c P).res e

  vdown_cost {C s K} (H : Hub C s K) {E : Geo}
      {X} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
      {w} {B : Box} {c : Tint} {P : ι → Pt} (hw : B.m ≤ w) (hc : c.F ≤ K)
      (hP : ∀ i, P i ∈ Defined E K.field)
      (hC : 0 ≤ C) :
    (H.vdown E l w B c P).CostBound H.cost
      (fun u ↦ ageBound E (jetBound C E) w B.band u c.F.field a P)

  vdown_indep {C s K} (H : Hub C s K) {E : Geo}
      {X} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
      {w} {B : Box} {c : Tint} (hw : B.m ≤ w) (hc : c.F ≤ K)
      {κ : Type} [Fintype κ] (P : κ → ι → Pt) (t : κ → ℝ) (j : ι)
      (hP : ∀ i k, P i k ∈ Defined E K.field)
      (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ a j)
      (hi : Function.Injective (fun i ↦ P i j)) :
    iSupIndep (fun i ↦ (H.vdown E l w B c (P i)).cut (Age.yPrefix j (t i)))

  vdown_spec_indep {C s K} (H : Hub C s K) {E : Geo}
      {X} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
      {w} {B : Box} {c : Tint} (hc : c.F ≤ K)
      {v : K.Pl} (ha : B.h * logp v.1 ≤ w) (hg : E.Good v.1)
      {κ : Type} [Fintype κ] (P : κ → ι → Pt) (t : κ → ℝ) (j : ι)
      (hP : ∀ i k, P i k ∈ Defined E K.field)
      (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ a j)
      (hi : Function.Injective (fun i ↦ P i j))
      (hsep : ∀ g ∈ c.colors hc, ∀ i i',
        contact E (.fin (v.twist g).lift) (P i j) (P i' j) = 0)
      (d : ℝ) :
    iSupIndep (fun i ↦ H.spec v d ((H.vdown E l w B c (P i)).cut (Age.yPrefix j (t i))))

  vdown_cross {C s K} (H : Hub C s K) {E : Geo}
      {X} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
      {w} {B B' : Box} {c : Tint} (hc : c.F ≤ K)
      {v : K.Pl} (ha : B.h * logp v.1 ≤ w) (ha' : B'.h * logp v.1 ≤ w)
      (hu : Unram c.F.field v.1)
      (i : ℤ) (hb : B'.band = B.band.shift (i * logp v.1))
      {P : ι → Pt} (hP : ∀ j, P j ∈ Defined E K.field)
      (β : ι → ℝ) {q q' : ℝ} (hq : q ≤ B.h) (hq' : q' ≤ B'.h)
      {d : ℝ} (hd : d ≤ logp v.1 * min B.band.lower B'.band.lower * (q' - q)) :
    H.spec v d ((H.vdown E l w B c P).cut (profileSupport q β)) ≤
      H.spec v d ((H.vdown E l w B'
        ⟨c.F, frobeniusAt (v.restrict hc).2 ^ (-i) * c.g⟩ P).cut (profileSupport q' β))

  vdown_contact {C s K} (H : Hub C s K) {E : Geo}
      {X} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
      {w} {B : Box} {c : Tint} (hc : c.F ≤ K)
      {v : K.Pl} (ha : B.h * logp v.1 ≤ w) (hg : E.Good v.1)
      {P Q : ι → Pt}
      (hP : ∀ i, P i ∈ Defined E K.field)
      (hQ : ∀ i, Q i ∈ Defined E K.field)
      (β : ι → ℝ) (j : ι) (hj : 0 < β j) (he : ∀ i, i ≠ j → P i = Q i)
      {b : ℝ} (hl : β j * logp v.1 ≤ b)
      (hb : ∀ g ∈ c.colors hc, b ≤ contact E (.fin (v.twist g).lift) (P j) (Q j))
      {q q' : ℝ} (hq' : q' ≤ B.h)
      {d : ℝ} (hd : d ≤ (b / β j) * B.band.lower * (q' - q)) :
    H.spec v d ((H.vdown E l w B c P).cut (profileSupport q β)) ≤
      H.spec v d ((H.vdown E l w B c Q).cut (profileSupport q' β))

export VDownAPI (vdown_repr' vdown_top vdown_select vdown_cost vdown_indep vdown_spec_indep
  vdown_cross vdown_contact)

variable [VDownAPI] {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K) {E : Geo}
    {X : Coord s} {ι : Type} [Fintype ι] {a : ι → ℝ} (l : Layout X a)
    {w : ℝ} {B B' : Box} {c : Tint} {P Q : ι → Pt}

lemma vdown_repr (hw : B.m ≤ w) (hc : c.F ≤ K)
    (hP : ∀ i, P i ∈ Defined E K.field) (d) :
    H.Represents B c ((H.vdown E l w B c P).cut d) (l.ann (l.jet E K P) d) :=
  H.vdown_repr' l hw hc hP hP _ _

set_option backward.isDefEq.respectTransparency false in
lemma vdown_congr (hw : B.m ≤ w) (hc : c.F ≤ K)
    (hP : ∀ i, P i ∈ Defined E K.field)
    (hQ : ∀ i, Q i ∈ Defined E K.field)
    {S : Set ι} (h : ∀ i ∈ S, P i = Q i)
    {d} (hd : Age.DependsOn d S) :
    (H.vdown E l w B c P).cut d = (H.vdown E l w B c Q).cut d := by
  classical
  obtain ⟨d, rfl⟩ := (Age.dependsOn_iff d S).mp hd
  let e := Function.Embedding.subtype S
  have he : P ∘ e = Q ∘ e := funext fun i ↦ h i i.property
  change ((H.vdown E l w B c P).res e).cut d = ((H.vdown E l w B c Q).res e).cut d
  rw [← H.vdown_select l hw hc hP, ← H.vdown_select l hw hc hQ, he]

variable [RepAPI]

lemma vdown_mono {c' : Tint} (hw : B'.m ≤ w) (hc : c.F ≤ K) (hc' : c'.F ≤ K)
    (hb : B ≤ B') (hs : c.colors hc ⊆ c'.colors hc')
    (hP : ∀ i, P i ∈ Defined E K.field) (d) :
    (H.vdown E l w B c P).cut d ≤ (H.vdown E l w B' c' P).cut d :=
  (H.vdown_repr l ((Box.m_mono hb).trans hw) hc hP d).le_of (H.vdown_repr l hw hc' hP d) hb hs
    fun _ _ ↦ .of_forall fun _ _ ↦ id

lemma vdown_split (hw : B.m ≤ w) {F : NF} (hc : c.F ≤ F) (hF : F ≤ K)
    (hP : ∀ i, P i ∈ Defined E K.field) (d) :
    (H.vdown E l w B c P).cut d =
      ⨆ g ∈ c.colors hc, (H.vdown E l w B ⟨F,g⟩ P).cut d :=
  (H.vdown_repr l hw (hc.trans hF) hP d).split hc fun _ _ ↦ H.vdown_repr l hw hF hP d

lemma vdown_parts (hw : B.m ≤ w) (hc : c.F ≤ K) {t} (ht : Band.Parts t B.band.lo B.band.hi)
    (hP : ∀ i, P i ∈ Defined E K.field) (d) :
    (H.vdown E l w B c P).cut d =
      ⨆ I ∈ t, (H.vdown E l w ⟨I,B.h,B.pos⟩ c P).cut d :=
  (H.vdown_repr l hw hc hP d).parts ht fun I hI ↦
    H.vdown_repr l ((Box.m_mono (B := ⟨I,B.h,B.pos⟩) (C := B)
      ⟨ht.sub hI, le_rfl⟩).trans hw) hc hP d

lemma vdown_extend (hw : B'.m ≤ w) (hc : c.F ≤ K)
    (hb : B.band = B'.band) (hh : B.h ≤ B'.h)
    (hP : ∀ i, P i ∈ Defined E K.field) (d) :
    (H.vdown E l w B c P).cut d =
      (H.vdown E l w B' c P).cut (d ⊓ Age.uPrefix B.h) := by
  have hw₀ : B.m ≤ w := (Box.m_mono ⟨hb.le, hh⟩).trans hw
  refine ((H.vdown_repr l hw₀ hc hP d).extend hb hh hw).eq ((H.vdown_repr l hw hc hP _).congr ?_)
  intro u _
  exact .of_forall fun _ _ ↦
    ⟨fun h hu j hm ↦ h j ⟨hm,hu⟩, fun h j hm ↦ h hm.2 j hm.1⟩

end C02.Hub
end OAI.NumberTheory.BSD
