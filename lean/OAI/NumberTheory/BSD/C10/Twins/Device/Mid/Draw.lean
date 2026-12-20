module

public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Sleeve
public import OAI.NumberTheory.BSD.C03.Transport.Link
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits
import OAI.NumberTheory.BSD.C03.Form.Maps

/-!
# Drawing a mask in a transport

The abstract (single index) setting: a mold per index on a clear ambient;
an ambient generic link. A form is drawn when obtained by applying the
transport to sleeves, identifying their fibers via the kernel inclusions.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10.Mid

variable {G : PhaseGroup} {B : Deck G} {C : AC} [C.Tensor]
variable {I : Type} {u : Ultrafilter I}
variable (P : AC.Transport u (fun _ => B.A) C)
variable {a a' : I → B.A.N.Obj} {y y' : C.G.Obj}

def Draw (K : ∀ i, Mold B (a i)) (h : P.G.Link (fun i => B.A.nG.obj (a i)) y)
    (F : C.Form y) : Prop :=
  ∃ (S : I → B.A.Bundle) (j : ∀ i, (S i).fiber ⟶ₒ B.A.nG.obj (a i)) (l : P.Link S F.bundle),
    (∀ i, (K i).Sleeve (S i) (j i)) ∧
      l.fiber.relHom h j y.id

variable {P} {K : ∀ i, Mold B (a i)}
variable {S : I → B.A.Bundle} {j : ∀ i, (S i).fiber ⟶ₒ B.A.nG.obj (a i)}

section existence
variable (h : P.G.Link (fun i => B.A.nG.obj (a i)) y)
variable (full : Tendsto (fun i => (a i).vol - len (K i).cut) u (𝓝 0))
variable (mom : Tendsto (fun i => (K i).mom) u (𝓝 0))
variable (s : ∀ i, (K i).Sleeve (S i) (j i))

theorem tendsto_vol {X : I → B.A.G.Obj} (g : P.G.Link X y) :
    Tendsto (fun i => (X i).vol) u (𝓝 y.vol) := by
  simpa only [Pi.one_apply, one_mul] using P.limit.tendsto_vol g

include s mom in
theorem tendsto_absMean :
    Tendsto (fun i => (S i).law.absMean) u (𝓝 0) :=
  mom.congr fun i => (s i).absMean.symm

include h full s

theorem tendsto_rank :
    Tendsto (fun i => (S i).rank) u (𝓝 y.vol) := by
  have hv : Tendsto (fun i => (a i).vol) u (𝓝 y.vol) := tendsto_vol h
  have t := hv.sub full
  rw [sub_zero] at t
  exact t.congr fun i => (sub_sub_cancel _ _).trans (s i).rank.symm

theorem exists_generic :
    ∃ g : P.G.Link (fun i => (S i).fiber) y, g.relHom h j y.id := by
  have t := tendsto_rank h full s
  have : P.G.adm (fun i => (S i).fiber) :=
    P.admG ⟨_, t.eventually (ge_mem_nhds (lt_add_one y.vol))⟩
  obtain ⟨x, ⟨g⟩⟩ := P.G.has this
  have hv : x.vol = y.vol := tendsto_nhds_unique (tendsto_vol g) t
  have rel := g.rel_map h j
  have inj := rel.injective fun i => (s i).injective
  have sur := Hom.range_eq_top.mp
    (eq_of_len_eq le_top ((Hom.len_map_of_injective inj ⊤).trans hv))
  let e : x ≅ₒ y := ⟨_, inj, sur⟩
  exact ⟨g.relink e, (g.rel_relink e).hom.of_comp_surjective sur rel⟩

include mom in
theorem ui : AC.UI u S := by
  refine ⟨⟨y.vol + 1, ?_⟩, fun _ hε => ⟨0, ?_⟩⟩
  · simpa only [AC.Bundle.mass_law] using!
      (tendsto_rank h full s).eventually_le_const (lt_add_one y.vol)
  · simpa only [Law.absMean_eq, neg_zero] using! (tendsto_absMean mom s).eventually_le_const hε

end existence

namespace Draw
variable {h : P.G.Link (fun i => B.A.nG.obj (a i)) y} {F F' : C.Form y}

theorem of_link {Y : C.Bundle} {h : P.G.Link (fun i => B.A.nG.obj (a i)) Y.fiber}
    (s : ∀ i, (K i).Sleeve (S i) (j i)) (l : P.Link S Y)
    (r : l.fiber.relHom h j Y.fiber.id) : Draw P K h Y.form :=
  ⟨_, _, l.relink Y.bundleIso, s,
    (l.rel_relink Y.bundleIso).fiber.hom.of_comp_surjective Function.surjective_id r⟩

theorem exists_draw (h : P.G.Link (fun i => B.A.nG.obj (a i)) y)
    (good : ∀ i, (K i).Good)
    (full : Tendsto (fun i => (a i).vol - len (K i).cut) u (𝓝 0))
    (mom : Tendsto (fun i => (K i).mom) u (𝓝 0)) :
    ∃ F, Draw P K h F := by
  choose S j s using fun i => Mold.Sleeve.exists_of_good (good i)
  obtain ⟨g, r⟩ := exists_generic h full s
  have uS := ui h full mom s
  exact ⟨_, of_link s (P.imageLink uS (P.C.root (P.adm_ui uS)) g) r⟩

variable (d : Draw P K h F)
include d

theorem neutral (mom : Tendsto (fun i => (K i).mom) u (𝓝 0)) :
    F.bundle.Neutral := by
  obtain ⟨S, j, l, s, _⟩ := d
  have e := tendsto_nhds_unique l.tendsto_law.law_absMean (tendsto_absMean mom s)
  rw [Law.absMean_eq, AC.Bundle.call_law, AC.Bundle.put_law] at e
  exact F.bundle.semistable_iff_slopes.mpr
    ((add_eq_zero_iff_of_nonneg (F.bundle.call_nonneg _) (F.bundle.put_nonneg _)).mp e)

theorem le (d' : Draw P K h F') : F ≤ F' := by
  obtain ⟨S, j, l, s, r⟩ := d
  obtain ⟨S', j', l', s', r'⟩ := d'
  choose f hf using fun i => (s i).exists_hom (s' i)
  have eq : (l.map l' f).fiber = y.id :=
    (r'.comp (l.rel_map l' f).fiber).congr_eq r hf
  have k := (l.map l' f).integral
  rw [eq] at k
  exact k

theorem unique (d' : Draw P K h F') : F = F' :=
  (d.le d').antisymm (d'.le d)

theorem via {e : ∀ i, a i ≅ₒ a' i} {w : y ≅ₒ y'}
    {h' : P.G.Link (fun i => B.A.nG.obj (a' i)) y'}
    (he : h.relHom h' (fun i => B.A.nG.map (e i).hom) w.hom) :
    Draw P (fun i => (K i).via (e i).hom) h' (F.transport w) := by
  obtain ⟨S, j, l, s, r⟩ := d
  let iso := F.bundle.transportIso w
  exact of_link (fun i => (s i).via (e i).injective) (l.relink iso)
    ((l.rel_relink iso).fiber.hom.of_comp_surjective w.surjective (he.comp r))

omit d in
private theorem law_call_pressure {A : AC} (X : A.Bundle) (t : ℝ) (p : Penalty X.Cut) :
    (X.D.penalize p).law.call (-t) = X.D.pressure t p :=
  congrFun (X.closed_D.penalize p).call_law _

theorem pressure {T : Type*} (t : ℝ) (p : Penalty T)
    (c : T → ∀ i, (a i).Cut) (U : T → y.Cut)
    (hc : ∀ x, h.relCut (fun i => B.A.nG.cut (c x i)) (U x)) :
    Tendsto (fun i => (K i).W t (p.push fun x => c x i)) u
      (𝓝 (F.bundle.D.pressure t (p.push U))) := by
  obtain ⟨S, j, l, s, r⟩ := d
  let V (x : T) (i : I) : (S i).Cut := (j i).comap (B.A.nG.cut (c x i))
  have eq : (fun x => l.fiber.cut (V x)) = U := by
    funext x
    exact ((r.comap (hc x)).eq).trans (Hom.id_comap _)
  have tlim := (l.tendsto_penalized (p.push V)).law_call (-t)
  rw [Penalty.push_push, eq, law_call_pressure] at tlim
  refine tlim.congr fun i => ?_
  rw [law_call_pressure, ← (s i).pressure, Penalty.push_push, Penalty.push_push,
    Penalty.push_push]

theorem upper {V : ∀ i, (B.A.nG.obj (a i)).Cut} {U : y.Cut} {p : ℝ}
    (hg : ∀ i, (B.A.nb (a i)).Good (V i)) (hle : ∀ i, V i ≤ (K i).cut)
    (rel : h.relCut V U)
    (hp : Tendsto (fun i => (K i).d (V i)) u (𝓝 p)) :
    F.bundle.Good U ∧ p ≤ F.bundle.price U := by
  obtain ⟨S, j, l, s, r⟩ := d
  rw [← ((r.comap rel).eq.trans (Hom.id_comap _))]
  refine l.upper_tendsto _ (.of_forall fun i => (s i).good_comap (hg i) (hle i)) ?_
  exact hp.congr fun i => ((s i).price_comap (hg i) (hle i)).symm

end Draw

theorem recover {Y : C.Bundle} {h : P.G.Link (fun i => B.A.nG.obj (a i)) Y.fiber}
    (s : ∀ i, (K i).Sleeve (S i) (j i)) (l : P.Link S Y)
    (r : l.fiber.relHom h j Y.fiber.id)
    {V : ∀ i, (B.A.nG.obj (a i)).Cut} {U : Y.Cut}
    (hg : ∀ i, (B.A.nb (a i)).Good (V i)) (hle : ∀ i, V i ≤ (K i).cut)
    (rel : h.relCut V U)
    (hU : Y.Good U)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u.toFilter, Y.price U - ε ≤ (K i).d (V i)) :
    l.Recover (fun i => (j i).comap (V i)) U := by
  have g := fun i => (s i).good_comap (hg i) (hle i)
  have e := (r.comap rel).eq.trans (Hom.id_comap _)
  refine ⟨g, e, hU, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨t, hx', ht⟩ := exists_between hx
    refine (hp _ (sub_pos.mpr ht)).mono fun i hi => ?_
    rw [sub_sub_cancel] at hi
    exact hx'.trans_le (hi.trans ((s i).price_comap (hg i) (hle i)).ge)
  · intro x hx
    rw [← e] at hx
    exact (l.eventually_price_lt _ (fun _ => hx)).mono fun i hi => hi (g i)

end OAI.NumberTheory.BSD.C10.Mid
