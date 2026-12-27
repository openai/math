module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SpotBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Laurent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.BandSystem

/-!
# Guarded Laurent bands

Besides the finite-spot technique and guarded quotient lemma,
use that any prescribed band is realized between two paid stages:
a second puncture can always absorb the pole debt.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits P3.Stars SharedCat Tail Wide

universe v
variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {X : Raw p C} {r : Rate p} {q : Spot p} {a b : PVec p}
  {c k l : ℝ} {v : p.V}

lemma Spot.paid_band (q : Spot p) [Finite q.Stars] (r : Rate p) (c) (v) (kl : k ≤ l) :
    ∃ a b, q.Paid r c a ∧ Bump v a b ∧ k = -b v ∧ l = -a v := by
  classical
  obtain ⟨d,hd⟩ := (q.eventually_paid r c).exists
  obtain ⟨w,n⟩ := exists_ne (v : p.V)
  let e := d.update w (d w + d v + l)
  refine ⟨e.update v (-l), e.update v (-k), ?_, Bump.updates v e (neg_le_neg kl),
    by simp [Finsupp.update_apply], by simp [Finsupp.update_apply]⟩
  intro s
  suffices deg (e.update v (-l)) = deg d by simpa [Rate.High, this] using hd s
  rw [deg_update, update_of_ne d _ n.symm, deg_update]
  ring

lemma shift_bump (ab : Bump v a b) (d : PVec p) :
    Bump v (a + d) (b + d) :=
  ⟨add_le_add_left ab.le _, fun n => congrArg (· + _) (ab.2 n)⟩

namespace FrameLaw

variable (h : FrameLaw X r)

def stripExpand (ha : q.Paid r c a) (v) (ka : k ≤ -a v) (l) :
    h.upper ha ⟶ h.strip q v k l where
  app s := X.expand (q.play s) c a v k l ka
  naturality _ _ f := (h.expand_scroll (ha.go f)
    (.elem (q.elem f) le_rfl le_rfl) ka ka).symm

lemma stripExpand_ses (ha : q.Paid r c a) (ab : Bump v a b) (kb : k = -b v) (la : l = -a v) :
    IsSES (h.raise ha ab.le) (h.stripExpand (ha.mono ab.le) v kb.le l) := by
  subst k; subst l
  exact .of_app fun s => h.expand_ses (ha s) ab

def stripTr (q : Spot p) (v) {k' l'} (i : k' ≤ k) (j : l' ≤ l) :
    h.strip q v k l ⟶ h.strip q v k' l' where
  app _ := X.scroll le_rfl ..
  naturality _ _ f :=
    (h.scroll_scroll (.elem (q.elem f) le_rfl le_rfl) (.self i j) (.elem (q.elem f) i j)).trans
      (h.scroll_scroll (.self i j) (.elem (q.elem f) le_rfl le_rfl)
        (.elem (q.elem f) i j)).symm

end FrameLaw

namespace Strong

variable (h : Strong X r) (q : Spot p) (v : p.V) (k l : ℝ)

lemma strip_shrink : AcyclicShrink (h.strip q v k l) := by
  rcases le_total l k with e | e
  · exact Spot.shrink_zero fun s => h.band_empty _ v e
  refine Spot.shrink_of_finite fun q' _ _ => ?_
  obtain ⟨a,b,ha,ab,kb,la⟩ := q'.paid_band r 0 v e
  exact Spot.shrink_quotient (h.stripExpand_ses ha ab kb la)
    (h.shrink q' ha) (h.shrink q' (ha.mono ab.le))

lemma strip_guard (t : BinaryCut ℝ Unit) (w : t.Within q.locus) :
    Guard (cutMap t w (h.stripTr q v
      (sub_le_self k (r.nonneg t v)) (sub_le_self l (r.nonneg t v)))) := by
  rcases le_total l k with e | e
  · exact Guard.of_pullback_source (Spot.cut_zero _ _ fun s => h.band_empty _ _ e)
  obtain ⟨q',fin,_,w'⟩ := Spot.finite_cut w
  obtain ⟨a,b,ha,ab,rfl,rfl⟩ := q'.paid_band r 0 v e
  have neg (c : PVec p) : -c v - r.guard t v = -(c + r.guard t) v := by
    rw [Finsupp.add_apply]; ring
  let i (z : ℝ) := sub_le_self z (r.nonneg t v)
  refine h.quotient_guard (h.stripTr q' v (i _) (i _))
    ha (ha.mono ab.le) le_rfl ab.le t w'
    (h.stripExpand_ses ha ab rfl rfl)
    (h.stripExpand_ses (ha.shift t) (shift_bump ab _) (neg b) (neg a)) ?_
  ext s

  exact h.expand_scroll (((ha.mono ab.le) s).inc (r.le_shift t b))
    (.self (i _) (i _)) le_rfl (neg b).le

lemma strip_epic_fixed (i : ℝ) :
    EpicShrink (h.strip (p.fixed i) v k l) :=
  (h.strip_shrink _ v k l).epic (p.stage.domain.habitat.fixed i)
    fun s => h.band_dead ((p.fixed i).play s) v k l

end Strong

lemma StableOn.strip_insert {A} (h : StableOn X r A) (a : q.inside A) :
    AcyclicInsert (h.strip q v k l) p.span p.bw :=
  Spot.insert_of_finite fun q' _ le => h.insert_strip q' (Spot.inside_of_le a le) v k l

/-- Fixed root at a subdomain. -/
@[instance_reducible]
def subFixed {u} (e : u ≤ p.Ok) (i : ℝ) : Spot p :=
  Spot.sub (q := p.fixed i) (Fixed.mono e i)

namespace Valid

variable (x : Valid X) (v : p.V) {u} (e : u ≤ p.Ok)
  (d : RootStrict ((restrict e).obj (x.bl v)))

def stripIso (i k l) :
    x.spec.strip (subFixed e i) v k l ≅ (d.root i).band k l :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    let q := subFixed e i
    exact (x.elem_app v (homOfLE (q.elem f).le) (q.elem f).2 k l).symm

lemma strip_tr_eq (i) {k' l'} (a : k' ≤ k) (b : l' ≤ l) :
    (d.root i).tr a b = (x.stripIso v e d i k l).inv ≫
      x.spec.stripTr (subFixed e i) v a b ≫ (x.stripIso v e d i k' l').hom := by
  ext s
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

lemma bl_basic_impl : d.Basic where
  empty s h k l := x.spec.band_dead ⟨_,e _ s.property⟩ v k l h
  epic i k l :=
    ((x.spec.strip_epic_fixed v k l i).restrict (Fixed.mono e i)).transport
      (x.stripIso v e d i k l)
  shrink i k l :=
    (x.spec.strip_shrink (subFixed e i) v k l).transport (x.stripIso v e d i k l)
  guard i t w := by
    refine ⟨_, x.rate.nonneg t v, fun k l => ?_⟩
    rw [x.strip_tr_eq v e d]
    exact ((x.spec.strip_guard (subFixed e i) v k l t w).post
      (cutMap t w (x.stripIso v e d i _ _).hom)).pre
        (cutMap t w (x.stripIso v e d i k l).inv)

lemma bl_insert_impl {A} (h : StableOn X r A) (a : ∀ s, u s → ↑s.face ⊆ A) :
    d.Insert p.span p.bw :=
  fun i k l => (h.strip_insert (q := subFixed e i) (fun s => a _ s.property.1)).transport
    (x.stripIso v e d i k l)

end Valid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
