module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Hom.AtlanticMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Window


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic
open CategoryTheory Depth Filter
open Wide Laurent

variable {V : Type} {o : V} {h : V → ℝ}
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] {T : TameSys C}
  [T.Law] [T.RankComplete] {P : Pack C} [T.Packs P]
variable (A : Atlantic o h T P) {B : Atlantic o h T P}

section
open Depth.RCat
variable [T.AllObj] [T.AllMap]

instance mono_exp (s : Finset V) (a : Pole V) (hs : o ∈ s) (v : V) :
    Mono (A.exp s a hs v) := by
  refine ⟨fun f g e => Point.post_ext fun x => ?_⟩
  rw [← sub_eq_zero, ← Point.total_eq_zero, ← G.total_exp A s a hs _ v, map_sub,
    ← Point.post_comp, e, Point.post_comp, sub_self, Point.total_zero]

end

variable {A} {D : Atlantic o h T P} {I : Type} {L : Filter I}

/-- Joint rank-depth estimates with common puncture. -/
structure Uniform (f : I → (A ⟶ B)) : Prop where
  atPlace (v : V) : RCat.Uniform (fun i => (f i).localMap v)
  large : ∀ᶠ s in atTop, ∀ hs i, Preserves (f i).localMap s 0 0 hs

/-- Null families with common puncture. -/
structure Fades (L : Filter I) (f : I → (A ⟶ B)) : Prop extends Uniform f where
  place (v : V) : RCat.Fades L (fun i => (f i).localMap v)

variable {f g : I → (A ⟶ B)} {d : I → (B ⟶ D)} (s : Finset V) (a b : Pole V) (hs : o ∈ s)

namespace Uniform

lemma const (m : A ⟶ B) : Uniform (fun _ : I => m) :=
  ⟨fun _ => .const _, m.large.mono fun _ t hs _ => t hs⟩

lemma comp (p : Uniform f) (q : Uniform d) :
    Uniform (fun i => f i ≫ d i) := by
  refine ⟨fun v => (p.atPlace v).comp (q.atPlace v),?_⟩
  filter_upwards [p.large,q.large] with _ u w hs i
  exact (u hs i).comp (w hs i)

lemma add (p : Uniform f) (q : Uniform g) :
    Uniform (fun i => f i + g i) := by
  refine ⟨fun v => (p.atPlace v).add (q.atPlace v),?_⟩
  filter_upwards [p.large,q.large] with _ u w hs i
  exact (u hs i).add (w hs i)

lemma neg (p : Uniform f) : Uniform (fun i => -f i) :=
  ⟨fun v => (p.atPlace v).neg,p.large.mono fun _ u hs i => (u hs i).neg⟩

lemma locals (p : Uniform f) : RCat.Uniform (fun i => (f i).locals s) :=
  .sigma (fun v => p.atPlace v)

lemma actΓ (p : Uniform f) : RCat.Uniform (fun i => (f i).actΓ s a b hs) :=
  .comp (.const _) ((p.locals s).comp (.const _))

lemma actY (p : Uniform f) : RCat.Uniform (fun i => (f i).actY s a b hs) :=
  .comp (.const _) ((p.locals s).comp (.const _))

end Uniform

namespace Fades

lemma const_iff [L.NeBot] (m : A ⟶ B) : Fades L (fun _ => m) ↔ m = 0 := by
  constructor
  · intro h
    exact hom_ext (fun v => (RCat.Fades.const_iff _).mp (h.place v))
  · rintro rfl
    exact ⟨.const _,fun _ => RCat.Fades.zero⟩

lemma pre (q : Fades L d) (p : Uniform f) : Fades L (fun i => f i ≫ d i) :=
  ⟨p.comp q.toUniform,fun v => (q.place v).pre (p.atPlace v)⟩

lemma post (p : Fades L f) (q : Uniform d) : Fades L (fun i => f i ≫ d i) :=
  ⟨p.toUniform.comp q,fun v => (p.place v).post (q.atPlace v)⟩

lemma add (p : Fades L f) (q : Fades L g) : Fades L (fun i => f i + g i) :=
  ⟨p.toUniform.add q.toUniform,fun v => (p.place v).add (q.place v)⟩

lemma neg (p : Fades L f) : Fades L (fun i => -f i) :=
  ⟨p.toUniform.neg,fun v => (p.place v).neg⟩

lemma locals (p : Fades L f) : RCat.Fades L (fun i => (f i).locals s) :=
  .sigma (fun v => p.place v)

lemma actΓ (p : Fades L f) : RCat.Fades L (fun i => (f i).actΓ s a b hs) :=
  ((p.locals s).post (.const _)).pre (.const _)

lemma actY (p : Fades L f) : RCat.Fades L (fun i => (f i).actY s a b hs) :=
  ((p.locals s).post (.const _)).pre (.const _)

end Fades

variable [T.AllObj] [T.AllMap]

/-- It suffices to test equality at just one place. -/
lemma local_ext (v : V) {f g : A ⟶ B} (h : f.localMap v = g.localMap v) : f = g := by
  apply hom_ext
  intro w
  by_cases e : v = w
  · exact e ▸ h
  obtain ⟨s,hs,hv,hw,p,q⟩ := ((eventually_finset_mem_atTop o).and
    ((eventually_finset_mem_atTop v).and
      ((eventually_finset_mem_atTop w).and (f.large.and g.large)))).exists
  have sq : f.actΓ s 0 0 hs = g.actΓ s 0 0 hs := by
    rw [← cancel_mono (B.exp s 0 hs v),
      Hom.actΓ_exp_of hs (p hs) ⟨v,hv⟩, Hom.actΓ_exp_of hs (q hs) ⟨v,hv⟩, h]
  have := A.epi_exp_point s 0 hs hw hv e
  rw [← cancel_epi (A.exp s 0 hs w), ← Hom.actΓ_exp_of hs (p hs) ⟨w,hw⟩,
    ← Hom.actΓ_exp_of hs (q hs) ⟨w,hw⟩, sq]

lemma finite_ext (v : V) (hv : v ≠ o) {f g : A ⟶ B} (h : f.finiteMap v hv = g.finiteMap v hv) :
    f = g := by
  refine local_ext v (MatSystem.hom_ext ?_)
  rw [f.match_local v hv, g.match_local v hv,h]

instance (v : V) : (localFunctor (o:=o) (T:=T) (h:=h) (P:=P) v).Faithful where
  map_injective := local_ext _

instance (v : V) (hv : v ≠ o) : (finiteFunctor (T:=T) (h:=h) (P:=P) v hv).Faithful where
  map_injective := finite_ext _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic
