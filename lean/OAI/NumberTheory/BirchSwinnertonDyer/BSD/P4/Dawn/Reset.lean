module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Facet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Calibration

/-!
# Reset connectors

This file brings the identifications at a reset tuning back to
the low tuning of the maneuver. We lower one axis at a time, by
the connector on a bicartesian square (`Facet`).

This preserves cohomology coefficient decorations and product
(`Stamp.Cross`). On the product with a positive face (first factor),
the connector signs by (-1)^p; we incorporate this sign into the
stamps on all solo negative and vacuum coefficients. This normalizes
products to the signless ones at the reset point (in particular,
to the client hook identifications).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Dawn

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat BSD.P4.Snake BSD.P4.Maneuver
open scoped Cut

attribute [local instance] Abelian.hasFiniteBiproducts

universe u v k l r s

variable {A B D : Room.{u,v,k,l,r,s}}

namespace Stamp

section
variable {x : A.P} {i j : ℤ}
  {X X' : A.View} {t : Facet X X'}

def jump (a : Stamp A x X' i) (h : t.Hop) (eq : i+1=j) (z : ℤˣ) : Stamp A x X j where
  iso := a.iso ≪≫ h.jump i j eq z
  thin n ne := (a.thin (n-1) (by omega)).of_iso (h.jump _ n (by omega) z).symm

@[reassoc]
lemma jump_hom (a : Stamp A x X' i) (h : t.Hop) (eq : i+1=j) (z : ℤˣ) :
    (a.jump h eq z).iso.hom = a.iso.hom ≫ (h.jump i j eq z).hom := rfl

lemma jump_along {x'} (a : Stamp A x X' i) (h : t.Hop) (eq : i+1=j) (z : ℤˣ)
    (e : x' ≅ x) :
    (a.jump h eq z).along e = (a.along e).jump h eq z :=
  Stamp.ext _ _ (assoc _ _ _).symm

lemma jump_same {L L' : A.Ch} {u : Facet L L'}
    (a : Stamp A x (A.see.obj L') i) (h : (u.map A.see).Hop) (eq : i+1=j) (z : ℤˣ) :
    Same (a.jump h eq z).native a.native := by
  apply Same.symm
  unfold Same
  rw [← (a.jump h eq z).iso.hom_inv_id, jump_hom, Facet.Hop.jump_hom]
  exact ((a.decorate_fits _).comp ((h.tight.fits_δ A.O i j eq).zsmul _)).comp
    ((a.jump h eq z).decorate_fits_inv _)

end

variable {m : Socket Form A B D}
  {X : A.View} {Y Y' : B.View} {Z Z' : D.View}
  {x : A.P} {y : B.P} {i j j₁ n n₁ : ℤ}
  {a : Stamp A x X i} {b : Stamp B y Y' j} {c : Stamp D (m.μ.obj x y) Z' n}
  {t : Facet Y Y'} {u : Facet Z Z'}
  {p : m.outer.obj X Y ⟶ Z} {p' : m.outer.obj X Y' ⟶ Z'}

lemma Cross.jump (prod : Cross m a b c p') (h : t.Hop) (k : u.Hop)
    (cmp : Facet.Compare (t.map (m.outer.left X)) u p p')
    (hy : B.Mild Y) (hy' : B.Mild Y')
    (ej : j+1=j₁) (en : n+1=n₁) :
    Cross m a (b.jump h ej i.negOnePow) (c.jump k en 1) p := by
  subst j₁ n₁
  have e : i + (j+1) = n+1 := by rw [← add_assoc, prod.eq]
  refine ⟨e, ?_⟩
  intro _ _
  have := B.lower hy'
  have := B.lower (B.mild_middle h.tight.ses hy hy')
  have := a.proj
  have := b.proj
  have := (b.jump h rfl i.negOnePow).proj
  obtain ⟨μ,cup⟩ := BiAdd.Cup.exists_cup ((m.reorder X Y).hom ≫ p) e
  refine (of_cup m a _ _ cup ?_).cup
  have w := prod.cup.δ₂ (p'' := (m.reorder X t.M).hom ≫ cmp.along)
    cup h.tight.ses k.tight.ses
    (by rw [m.naturality_assoc, assoc]; exact _ ≫= cmp.along_f)
    (by rw [m.naturality_assoc, assoc]; exact _ ≫= cmp.along_g)
  rw [jump_hom,jump_hom,Facet.Hop.jump_hom,Facet.Hop.jump_hom,
    Units.val_one,one_smul]
  rw [← comp_id a.iso.hom, BiAdd.map_comp, assoc,
    BiAdd.map_zsmul₂, zsmul_comp, w, join_hom_assoc]

end Stamp

variable {T : Theme} {p : ℤ}

structure Skip (base : Form) (S : Finset ℝ) (L H : Beat T p) where
  a : ℝ
  mem : a ∈ S
  internal : a ∈ T.A
  part : ∃ s ⊆ S, a ∉ s ∧ base + T.raise s = L.t
  top : L.t + T.pin a false + T.pin a true = H.t
  solo : H.n+1=L.n

lemma skip_induction (P : Beat T p → Prop)
    {S : Finset ℝ} (internal : S ⊆ T.A) {L H : Beat T p}
    (step : ∀ ⦃M N⦄, Skip L.t S M N → P N → P M)
    {s} (sub : s ⊆ S) (top : L.t + T.raise s = H.t) (height : H.n+s.card=L.n) :
    P H → P L := by
  induction s using Finset.induction_on generalizing H with
  | empty =>
    have : L = H := by
      have := L.eq
      have := H.eq
      refine Beat.ext ?_ (by simpa using height.symm) (by simp at height; omega)
      simpa [Theme.raise] using top
    rw [this]
    exact id
  | @insert a s na ih =>
    intro h
    obtain ⟨ha,sub'⟩ := Finset.insert_subset_iff.mp sub
    let M : Beat T p := ⟨L.t + T.raise s,
      L.here.add (T.crop_raise_same (sub'.trans internal)), H.n+1, _, rfl⟩
    apply ih (H := M) sub' rfl
    · rw [Finset.card_insert_of_notMem na] at height
      change H.n+1 + _ = _
      omega
    refine step ⟨a,ha,internal ha,⟨s,sub',na,rfl⟩,?_,rfl⟩ h
    rw [← top, T.raise_insert na]
    dsimp [M]
    abel

namespace Skip

variable {base : Form} {S : Finset ℝ} {L H : Beat T p} (k : Skip base S L H)
include k

lemma joint : H.joint+1=L.joint := by rw [← L.eq, ← H.eq, add_assoc, k.solo]

abbrev facet : Facet L.t H.t where
  A := L.t + T.pin k.a false
  B := L.t + T.pin k.a true
  p := P2.stepR ..
  q := P2.stepR ..
  r := P2.stepR _ _ ≫ eqToHom k.top
  s := P2.stepL _ _ _ ≫ eqToHom k.top

abbrev on (W : Form ⥤ A.Ch) := (k.facet.map W).map A.see

lemma hop {W : Form ⥤ A.Ch} (h : Opens T (W ⋙ A.see) base S) : (k.on W).Hop := by
  have z (i) : (A.see.obj (W.obj (L.t + T.pin k.a i))).Acyclic := by
    obtain ⟨s,sub,na,w⟩ := k.part
    rw [← w]
    exact h.vanish k.mem sub na i
  change (k.facet.map (W ⋙ A.see)).Hop
  refine ⟨Facet.tight _ ?_ ?_,z false,z true⟩
  · exact (h.cart k.mem).at' rfl rfl k.top _ _ _ _
  · exact (h.cocart k.mem).at' rfl rfl k.top _ _ _ _

/-- A product comparison along a resetting step. -/
def compare (m : Socket Form A B D) {X Y Z} (e : m.split.Expo X Y Z)
    (spot : ∀ {t}, Here T.A t → m.Spot t 0 t t) :
    Facet.Compare ((k.on Y).map (m.outer.left _)) (k.on Z)
      (m.raw e (spot L.here)).hom (m.raw e (spot H.here)).hom := by
  have ha : Here T.A k.facet.A := L.here.add (T.crop_pin k.internal _)
  have hb : Here T.A k.facet.B := L.here.add (T.crop_pin k.internal _)
  have w {t t'} (h : Here T.A t) (h' : Here T.A t') (f : t ⟶ t') :
      m.outer.map (𝟙 _) (B.see.map (Y.map f)) ≫ (m.raw e (spot h')).hom =
        (m.raw e (spot h)).hom ≫ D.see.map (Z.map f) := by
    rw [← A.see.map_id, ← X.map_id]
    exact m.raw_nat e _ _ f.le (𝟙 _) f f
  exact
    { a := (m.raw e (spot ha)).hom
      b := (m.raw e (spot hb)).hom
      pa := w L.here ha k.facet.p
      qb := w L.here hb k.facet.q
      ry := w ha H.here k.facet.r
      sy := w hb H.here k.facet.s }

abbrev lowerStamps {I : Type*} [Category* I] {x : I ⥤ A.P} {Y : I ⥤ Form ⥤ A.Ch}
    (c : Stamps A x (Y ⋙ A.readout H.t) H.joint)
    (op : ∀ s, Opens T (Y.obj s ⋙ A.see) base S) :
    Stamps A x (Y ⋙ A.readout L.t) L.joint where
  cell i := (c.cell i).jump (k.hop (op i)) k.joint 1
  comm {i j} f := by
    rw [Stamp.jump_hom, Stamp.jump_hom, c.comm_assoc, assoc]
    congr 1
    exact Facet.Hop.natural _ _ (k.facet.natural (Functor.whiskerRight (Y.map f) A.see)) ..

end Skip

end BSD.P4.Dawn

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat BSD.P4.Snake BSD.P4.Maneuver
open scoped Cut

namespace BSD.P4.Dawn

variable {T : Theme} {p : ℤ} {o : Pit} {D : Show T o} {x : Lyrics T o.key p}
  {e : D.Exposure} {v : Wings D x} {L H : Beat T p}
  (r : D.Restores)
include r

lemma Ends.lower_step (c : Ends e v H) (k : Skip 0 T.A L H) :
    ∃ l : Ends e v L, l.tips.Equal c.tips := by
  have hu := k.hop r.u
  have hw := k.hop r.w
  have hj s := k.hop (r.y s)
  refine ⟨⟨c.u.jump hu k.solo p.negOnePow,
    c.w.jump hw k.solo p.negOnePow,
    k.lowerStamps c.joint r.y, ?_, ?_⟩,
    c.u.jump_same hu k.solo _, c.w.jump_same hw k.solo _⟩
  · intro s
    dsimp only [Skip.lowerStamps]
    rw [Stamp.jump_along]
    exact (c.left s).jump hu (hj _) (k.compare (o.merge T .bal).rev (e.lSlot s) Here.l)
      (e.u_mild _) (e.u_mild _) k.solo k.joint
  · intro s
    dsimp only [Skip.lowerStamps]
    rw [Stamp.jump_along]
    exact (c.right s).jump hw (hj _) (k.compare (o.merge T .bal').forward (e.bSlot s) Here.b)
      (e.w_mild _) (e.w_mild _) k.solo k.joint

lemma Ends.lower (c : Ends e v (Tuning.reset T p).vac) :
    ∃ l : Ends e v (Tuning.low T p).vac, l.tips.Equal c.tips := by
  refine skip_induction (fun L => ∃ l : Ends e v L, l.tips.Equal c.tips)
    (Finset.Subset.refl T.A) ?_ (Finset.Subset.refl T.A) (zero_add _) (zero_add _) ⟨c,.refl _⟩
  rintro _ _ k ⟨h,w⟩
  obtain ⟨l,z⟩ := h.lower_step r k
  exact ⟨l,z.trans w⟩

variable {n} {a : Notehead T p n}

lemma Node.lower_step (c : Node e v a H)
    (k : Skip (T.scene.prev T.A a.a) (after T a.a) L H) :
    ∃ l : Node e v a L, l.staff.Equal c.staff := by
  have hn := k.hop (r.neg a.mem)
  have hb s := k.hop (r.ba a.mem s)
  have hl s := k.hop (r.al a.mem s)
  refine ⟨⟨c.neg.jump hn k.solo p.negOnePow,
    fun s => (c.ba s).jump (hb s) k.joint 1,
    fun s => (c.al s).jump (hl s) k.joint 1,
    ?_, ?_⟩,
    c.neg.jump_same hn k.solo _,
    fun s => (c.ba s).jump_same (hb s) k.joint _,
    fun s => (c.al s).jump_same (hl s) k.joint _⟩
  · exact fun s => (c.left s).jump hn (hl s)
      (k.compare (o.merge T .al).rev (e.alSlot _ s) Here.al)
      (e.neg_mild ..) (e.neg_mild ..) k.solo k.joint
  · exact fun s => (c.right s).jump hn (hb s)
      (k.compare (o.merge T .ba).forward (e.baSlot _ s) Here.ba)
      (e.neg_mild ..) (e.neg_mild ..) k.solo k.joint

lemma Node.lower (c : Node e v a ((Tuning.reset T p).back a)) :
    ∃ l : Node e v a ((Tuning.low T p).back a), l.staff.Equal c.staff := by
  refine skip_induction (fun L => ∃ l : Node e v a L, l.staff.Equal c.staff)
    (after_sub T a.a) ?_ (Finset.Subset.refl _) rfl ?_ ⟨c,.refl _⟩
  · rintro _ _ k ⟨h,w⟩
    obtain ⟨l,z⟩ := h.lower_step r k
    exact ⟨l,z.trans w⟩
  · have := a.note_eq
    unfold note at this
    have := after_card a.mem
    change 1-p + (after T a.a).card = T.A.card - n
    omega

/-- Reset calibration gives low calibration without changing
the meaning of strictness. -/
theorem Calibration.lower (c : Calibration e x (Tuning.reset T p)) :
    ∃ l : Calibration e x (Tuning.low T p), l.credits.Equal c.credits := by
  obtain ⟨ends,h⟩ := c.ends.lower r
  choose node hh using fun n (a : Notehead T p n) => (c.node a).lower r
  exact ⟨⟨c.wings, ends, node _⟩, h, hh _⟩

end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
