module

public import OAI.NumberTheory.BSD.C12.Diag.Laws
public import OAI.NumberTheory.BSD.C06.Decor.Basic
public import OAI.NumberTheory.BSD.Cat.Arrow.Metric
import OAI.NumberTheory.BSD.C06.Decor.Strict
import OAI.NumberTheory.BSD.Cat.Form.PoleDefs

/-!
# Strict calculus of interval diagrams

* Strict embeddings and projections, cancellation for good arrows
* Transfer of witnesses
* Strictness preserved under rotations
* Decor.Lawful and Orbits
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Deck.Screen
open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {X Y Z : s.B.G.Obj}
variable {r : s.Rep f X} {t : s.Rep f Y} {v : s.Rep f Z}
variable {g : X ⟶ₒ Y} {k : Y ⟶ₒ Z} {e : X ≅ₒ Y}
variable {U : X.Cut} {V : Y.Cut} {b c : I → ℝ}

namespace Rep

theorem Good.embeds {p : Y ⟶ₒ X} (hg : r.Good t g)
    (hp : t.Good r p) (h : p.comp g = X.id) : r.Embeds t g :=
  ⟨hg, fun z => (hg.integral z).embeds (hp.integral z) h⟩

theorem Good.projects {p : Y ⟶ₒ X} (hg : r.Good t g)
    (hp : t.Good r p) (h : g.comp p = Y.id) : r.Projects t g :=
  ⟨hg, fun z => (hg.integral z).projects (hp.integral z) h⟩

theorem GoodIso.embeds (h : r.GoodIso t e) : r.Embeds t e.hom :=
  h.hom.embeds h.inv (Hom.ext fun x => e.symm_apply_apply x)

theorem GoodIso.projects (h : r.GoodIso t e) : r.Projects t e.hom :=
  h.hom.projects h.inv (Hom.ext fun y => e.apply_symm_apply y)

theorem Embeds.injective (h : r.Embeds t g) : Function.Injective g := (h.form 1).injective
theorem Projects.surjective (h : r.Projects t g) : Function.Surjective g := (h.form 1).surjective

namespace Good

theorem strict_iff (hg : r.Good t g) (z) :
    (r.form z).IsStrict (t.form z) g ↔ r.Balance t g ⊤ ⊥ z := by
  rw [Balance, top_inf_eq, Hom.comap_bot, sup_bot_eq, Hom.map_top,
    Form.deg_top, Form.deg_bot, add_zero]
  exact ⟨fun h => h.balance.symm, fun h => ⟨hg.integral z, h.symm⟩⟩

end Good

private theorem balance_price (hU : r.Witness U) (hV : t.Witness V)
    (hK : r.Witness (U ⊓ g.comap V)) (hR : t.Witness (g.map U ⊔ V)) (z) :
    r.Balance t g U V z ↔
      (r.form z).price U + (t.form z).price V =
        (r.form z).price (U ⊓ g.comap V) + (t.form z).price (g.map U ⊔ V) := by
  rw [Balance, Form.deg_eq _ (hU.form_good z), Form.deg_eq _ (hV.form_good z),
    Form.deg_eq _ (hK.form_good z), Form.deg_eq _ (hR.form_good z),
    ← WithBot.coe_add, ← WithBot.coe_add]
  exact WithBot.coe_eq_coe

variable [s.Rules f]

namespace Good

/-- Balance at one extends by price scaling on the resulting witnesses. -/
theorem balance (hg : r.Good t g) (hU : r.Witness U) (hV : t.Witness V)
    (hr : r.Valid b) (ht : t.Valid c)
    (hb : r.Balance t g U V 1) (z) : r.Balance t g U V z := by
  obtain ⟨hK, hR⟩ := hg.pushPull_one hU hV hr ht hb
  rw [balance_price hU hV hK hR] at hb ⊢
  rw [hU.form_price hr z, hV.form_price ht z, hK.form_price hr z, hR.form_price ht z,
    ← mul_add, ← mul_add, hb]

/-- Strictness at one is preserved under rotation. -/
theorem strict (hg : r.Good t g) (hr : r.Valid b) (ht : t.Valid c)
    (h : (r.form 1).IsStrict (t.form 1) g) (z) : (r.form z).IsStrict (t.form z) g := by
  rw [hg.strict_iff] at h ⊢
  exact hg.balance (.top _) (.bot _) hr ht h z

theorem embeds_of_one (hg : r.Good t g) (hr : r.Valid b) (ht : t.Valid c)
    (h : (r.form 1).Embeds (t.form 1) g) : r.Embeds t g :=
  ⟨hg, fun z => ⟨hg.strict hr ht h.strict z, h.injective⟩⟩

theorem projects_of_one (hg : r.Good t g) (hr : r.Valid b) (ht : t.Valid c)
    (h : (r.form 1).Projects (t.form 1) g) : r.Projects t g :=
  ⟨hg, fun z => ⟨hg.strict hr ht h.strict z, h.surjective⟩⟩

theorem witness_ker_range (hg : r.Good t g)
    (hs : ∀ z, (r.form z).IsStrict (t.form z) g) :
    r.Witness g.ker ∧ t.Witness g.range := by
  have h := hg.pushPull (.top _) (.bot _) (fun z => (hg.strict_iff z).mp (hs z))
  rwa [top_inf_eq, Hom.comap_bot, sup_bot_eq, Hom.map_top] at h

theorem witness_ker (hg : r.Good t g) (hs : ∀ z, (r.form z).IsStrict (t.form z) g) :
    r.Witness g.ker :=
  (hg.witness_ker_range hs).1

theorem witness_range (hg : r.Good t g) (hs : ∀ z, (r.form z).IsStrict (t.form z) g) :
    t.Witness g.range :=
  (hg.witness_ker_range hs).2

end Good

namespace Witness

theorem inf_sup {V : X.Cut} (hU : r.Witness U) (hV : r.Witness V)
    (h : ∀ z, (r.form z).deg U + (r.form z).deg V =
      (r.form z).deg (U ⊓ V) + (r.form z).deg (U ⊔ V)) :
    r.Witness (U ⊓ V) ∧ r.Witness (U ⊔ V) := by
  have hb : ∀ z, r.Balance r X.id U V z := by
    intro z; rw [Balance, Hom.id_comap, Hom.id_map, h]
  simpa only [Hom.id_comap, Hom.id_map] using (Good.id r).pushPull hU hV hb

theorem inf_sup_one {V : X.Cut} (hU : r.Witness U) (hV : r.Witness V) (hr : r.Valid b)
    (h : (r.form 1).deg U + (r.form 1).deg V =
      (r.form 1).deg (U ⊓ V) + (r.form 1).deg (U ⊔ V)) :
    r.Witness (U ⊓ V) ∧ r.Witness (U ⊔ V) := by
  have hb : r.Balance r X.id U V 1 := by
    rw [Balance, Hom.id_comap, Hom.id_map, h]
  simpa only [Hom.id_comap, Hom.id_map] using (Good.id r).pushPull_one hU hV hr hr hb

end Witness

namespace Embeds

theorem witness_range (hg : r.Embeds t g) : t.Witness g.range :=
  hg.good.witness_range (fun z => (hg.form z).strict)

theorem witness_map_iff (hg : r.Embeds t g) (U : X.Cut) :
    t.Witness (g.map U) ↔ r.Witness U := by
  have eq : ⊤ ⊓ g.comap (g.map U) = U := by
    rw [top_inf_eq, Hom.comap_map_of_injective hg.injective]
  constructor
  · intro h
    have hb (z) : r.Balance t g ⊤ (g.map U) z := by
      rw [Balance, eq, Hom.map_top, sup_eq_left.mpr (g.map_le_range U),
        (hg.form z).deg_map, Form.deg_top, (hg.form z).mass_eq, add_comm]
    exact eq ▸ (hg.good.pushPull (.top _) h hb).1
  · intro h
    have hb (z) : r.Balance t g U ⊥ z := by
      rw [Balance, Hom.comap_bot, Hom.ker_eq_bot.mpr hg.injective, inf_bot_eq,
        sup_bot_eq, Form.deg_bot, Form.deg_bot, (hg.form z).deg_map, add_comm]
    simpa only [sup_bot_eq] using (hg.good.pushPull h (.bot _) hb).2

theorem id (r : s.Rep f X) : r.Embeds r X.id := (GoodIso.refl r).embeds

theorem comp (hk : t.Embeds v k) (hg : r.Embeds t g) : r.Embeds v (k.comp g) :=
  ⟨hk.good.comp hg.good, fun z => (hk.form z).comp (hg.form z)⟩

end Embeds

namespace Projects

theorem witness_ker (hg : r.Projects t g) : r.Witness g.ker :=
  hg.good.witness_ker (fun z => (hg.form z).strict)

theorem witness_comap_iff (hg : r.Projects t g) (V : Y.Cut) :
    r.Witness (g.comap V) ↔ t.Witness V := by
  constructor
  · intro h
    have eq : g.map (g.comap V) ⊔ ⊥ = V := by
      rw [sup_bot_eq, Hom.map_comap_of_surjective hg.surjective]
    have hb (z) : r.Balance t g (g.comap V) ⊥ z := by
      rw [Balance, eq, Hom.comap_bot, inf_eq_right.mpr (g.ker_le_comap V),
        (hg.form z).deg_comap, Form.deg_bot, add_zero]
    have hh := (hg.good.pushPull h (.bot _) hb).2
    rwa [eq] at hh
  · intro h
    have hb (z) : r.Balance t g ⊤ V z := by
      rw [Balance, top_inf_eq, Hom.map_top, (hg.form z).deg_comap,
        Form.deg_top, ← (hg.form z).strict.balance, Hom.range_eq_top.mpr hg.surjective,
        top_sup_eq, add_right_comm]
    simpa only [top_inf_eq] using (hg.good.pushPull (.top _) h hb).1

theorem id (r : s.Rep f X) : r.Projects r X.id := (GoodIso.refl r).projects

theorem comp (hk : t.Projects v k) (hg : r.Projects t g) : r.Projects v (k.comp g) :=
  ⟨hk.good.comp hg.good, fun z => (hk.form z).comp (hg.form z)⟩

end Projects

theorem GoodIso.witness_map_iff (he : r.GoodIso t e) (U : X.Cut) :
    t.Witness (e.hom.map U) ↔ r.Witness U :=
  he.embeds.witness_map_iff U

theorem GoodIso.witness_comap_iff (he : r.GoodIso t e) (V : Y.Cut) :
    r.Witness (e.hom.comap V) ↔ t.Witness V :=
  he.projects.witness_comap_iff V

theorem GoodIso.witness_iff {t : s.Rep f X} (he : r.GoodIso t (.refl X)) (U : X.Cut) :
    t.Witness U ↔ r.Witness U := by
  have h : t.Witness (X.id.map U) ↔ _ := he.witness_map_iff U
  rwa [Hom.id_map] at h

/-! ### Cancellation

If a composite through a good embedding is good, recover the
graph of the first factor as the kernel of a good strict row map.
Dually for projections.
-/

theorem Embeds.cancel_good (hk : t.Embeds v k) (h : r.Good v (k.comp g)) :
    r.Good t g := by
  refine ⟨fun z => (hk.form z).cancel_integral (h.integral z), ?_⟩
  let q := (-g).desc Y.id
  have G : (r.prod t).Good v (k.comp q) := by
    have eq : k.comp q = (-(k.comp g)).desc k := by
      ext x
      exact (map_add k (-(g x.1)) x.2).trans (congrArg (· + k x.2) (map_neg k _))
    rw [eq]
    exact h.neg.desc hk.good
  have hs (z) : ((r.prod t).form z).IsStrict (v.form z) (k.comp q) := by
    rw [(hk.form z).strict_comp_iff]
    have i := (hk.form z).cancel_integral (G.integral z)
    have e : q.comp (X.inr Y) = Y.id := by
      ext y; change (-g) 0 + y = y; rw [map_zero, zero_add]
    exact (i.projects ((Good.inr r t).integral z) e).strict
  have eq : g.graph = (k.comp q).ker := by
    ext x
    rw [Hom.mem_graph, Hom.mem_ker, Hom.comp_apply, ← map_zero k, hk.injective.eq_iff]
    exact neg_add_eq_zero.symm
  rw [eq]
  exact G.witness_ker hs

theorem Projects.cancel_good (hg : r.Projects t g) (h : r.Good v (k.comp g)) :
    t.Good v k := by
  refine ⟨fun z => (hg.form z).cancel_integral (h.integral z), ?_⟩
  let q := Y.id.prod k
  have G : r.Good (t.prod v) (q.comp g) := hg.good.prod h
  have hs (z) : (r.form z).IsStrict ((t.prod v).form z) (q.comp g) := by
    rw [(hg.form z).strict_comp_iff]
    have i := (hg.form z).cancel_integral (G.integral z)
    exact (i.embeds ((Good.fst t v).integral z) rfl).strict
  have eq : k.graph = (q.comp g).range := by
    ext y
    rw [Hom.mem_graph, Hom.mem_range]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hg.surjective y.1
      exact ⟨x, Prod.ext hx ((congrArg k hx).trans h)⟩
    · rintro ⟨_, rfl⟩; rfl
  rw [eq]
  exact G.witness_range hs

theorem Embeds.good_comp_iff (hk : t.Embeds v k) :
    r.Good v (k.comp g) ↔ r.Good t g :=
  ⟨hk.cancel_good, hk.good.comp⟩

theorem Projects.good_comp_iff (hg : r.Projects t g) :
    r.Good v (k.comp g) ↔ t.Good v k :=
  ⟨hg.cancel_good, fun hk => hk.comp hg.good⟩

theorem Embeds.comp_iff (hk : t.Embeds v k) :
    r.Embeds v (k.comp g) ↔ r.Embeds t g :=
  ⟨fun h => ⟨hk.cancel_good h.good, fun z => (hk.form z).comp_iff.mp (h.form z)⟩, hk.comp⟩

theorem Projects.comp_iff (hg : r.Projects t g) :
    r.Projects v (k.comp g) ↔ t.Projects v k :=
  ⟨fun h => ⟨hg.cancel_good h.good, fun z => (hg.form z).comp_iff.mp (h.form z)⟩,
    fun hk => hk.comp hg⟩

theorem Embeds.goodIso {e : X ≅ₒ Y} (h : r.Embeds t e.hom) : r.GoodIso t e := by
  have eq : e.hom.comp e.symm.hom = Y.id := Hom.ext fun y => e.apply_symm_apply y
  exact ⟨h.good, h.cancel_good (by rw [eq]; exact .id _)⟩

theorem Projects.goodIso {e : X ≅ₒ Y} (h : r.Projects t e.hom) : r.GoodIso t e := by
  have eq : e.symm.hom.comp e.hom = X.id := Hom.ext fun x => e.symm_apply_apply x
  exact ⟨h.good, h.cancel_good (by rw [eq]; exact .id _)⟩

end Rep

/-! ### Decor -/

open Rep

theorem exists_valid_zero (s : D.Screen I) (f : Facet) (b : I → ℝ) (X : s.B.G.Obj)
    [Subsingleton X] : ∃ r : s.Rep f X, r.Valid b := by
  let m : Empty → s.Rep f X := Empty.elim
  have h : (Rep.pi m).Valid b := .pi (fun i => i.elim)
  let e : s.B.G.pi (fun _ : Empty => X) ≅ₒ X :=
    ⟨0, fun {_ _} _ => funext (fun i => i.elim), fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  exact ⟨_, h.rebase e⟩

variable [s.Rules f]

omit [s.Rules f] in
theorem repGood {x : (s.decor f b).Raw X} {y : (s.decor f b).Raw Y} (h : (s.decor f b).Good x y g) :
    x.val.Good y.val g := h

private theorem lawful (b : I → ℝ) : (s.decor f b).Lawful where
  integral h := (repGood h).integral 1
  good_id x := Good.id x.val
  good_comp h k := (repGood h).comp (repGood k)
  good_zero x y := Good.zero x.val y.val
  good_sub h k := (repGood h).sub (repGood k)
  transport x e := ⟨⟨_, x.property.rebase e⟩,
    (x.val.goodIso_rebase e).hom, (x.val.goodIso_rebase e).inv⟩
  zero X h := by
    obtain ⟨r, hr⟩ := s.exists_valid_zero f b X
    exact ⟨⟨r, hr⟩⟩
  prod x y := ⟨⟨_, x.property.prod y.property⟩,
    Good.fst x.val y.val, Good.snd x.val y.val, Good.inl x.val y.val, Good.inr x.val y.val⟩
  ker {X Y x y g} h hs := by
    have hg := repGood h
    have hw := hg.witness_ker (hg.strict x.property y.property hs)
    obtain ⟨t, ht, ht'⟩ := hw.exists_sub
    exact ⟨⟨t, ht' x.property⟩, ht.good, ht.form 1⟩
  coker {X Y x y g} h hs := by
    have hg := repGood h
    have hw := hg.witness_range (hg.strict x.property y.property hs)
    obtain ⟨t, ht, ht'⟩ := hw.exists_quot
    exact ⟨⟨t, ht' y.property⟩, ht.good, ht.form 1⟩
  cancel_mono {_ _ _ _ y z _ _} h hs h' :=
    ((repGood h).embeds_of_one y.property z.property hs).cancel_good (repGood h')
  cancel_epi {_ _ _ x y _ _ _} h hs h' :=
    ((repGood h).projects_of_one x.property y.property hs).cancel_good (repGood h')

instance orbits : s.Orbits f where
  lawful := lawful
  push_lawful {b c z} e := by
    have : (s.decor f c).Lawful := lawful _
    apply Decor.Push.lawful_ofRaw _ (pushRaw_good e)
    intro X Y x y g h hs
    exact (repGood h).strict x.property y.property hs (z * 1)

theorem pushAs_allows_iff {z : f.Zs I G} (e : z.scale b = c)
    (x : (s.decor f b).Mark X) (y : (s.decor f b).Mark Y) :
    ((s.pushAs e).map x).Allows ((s.pushAs e).map y) g ↔ x.Allows y g := by
  rw [pushAs_eq, pushAs_eq, Valid.allows_mark, good_rotate_iff]
  rfl

namespace Rep.Valid

theorem mark_rebase (hr : r.Valid b) (e : X ≅ₒ Y) :
    (hr.rebase e).mark = hr.mark.transport e := by
  symm
  rw [Decor.Mark.transport_eq_iff, allows_mark, allows_mark]
  exact ⟨(r.goodIso_rebase e).hom, (r.goodIso_rebase e).inv⟩

theorem mark_prod (hr : r.Valid b) (ht : t.Valid b) :
    (hr.prod ht).mark = hr.mark.prod ht.mark := by
  symm
  rw [Decor.Mark.prod_eq_iff]
  simp only [allows_mark]
  exact ⟨⟨.inl .., .inr ..⟩, .fst .., .snd ..⟩

theorem mark_pi {α : Type} [Finite α] {A : α → s.B.G.Obj} {m : ∀ j, s.Rep f (A j)}
    (h : ∀ j, (m j).Valid b) :
    (pi h).mark = Decor.Mark.pi (fun j => (h j).mark) := by
  classical
  symm
  rw [Decor.Mark.pi_eq_iff]
  simp only [allows_mark]
  exact ⟨Good.single m, Good.eval m⟩

end Rep.Valid

/-! ### Closed arrow sets -/

namespace Rep
open Filter
open scoped Topology

omit [s.Rules f] in
private theorem graph_props (h : (r.bundle 1).Integral (t.bundle 1) g) :
    ((r.prod t).bundle 1).Good g.graph ∧ ((r.prod t).bundle 1).price g.graph = (r.bundle 1).mass :=
  (Bundle.deg_eq_coe _).mp ((Bundle.integral_iff_graph _ _ _).mp h)

/-- Diagram arrow condition is closed in rank distance. -/
theorem Valid.isClosed_good (hr : r.Valid b) (ht : t.Valid b) :
    IsClosed {g | r.Good t g} := by
  apply IsSeqClosed.isClosed
  intro k g hk lim
  change ∀ n, r.Good t (k n) at hk
  have lim' := Hom.continuous_graph.tendsto g |>.comp lim
  have hi (z) : (r.bundle z).Integral (t.bundle z) g := by
    rw [Bundle.integral_iff_le_deg]
    apply (Bundle.deg_closed _ _).mem_of_tendsto lim'
    exact Eventually.of_forall (fun n =>
      (Bundle.integral_iff_le_deg ..).mp ((hk n).integral_bundle z))
  obtain ⟨hG, hp⟩ := graph_props (hi 1)
  refine ⟨fun z => (Bundle.form_integral ..).mpr (hi z), ?_⟩
  apply Witness.of_tendsto (hr.prod ht) (fun n => (hk n).witness) lim' hG
  rw [hp]
  exact tendsto_const_nhds.congr
    (fun n => (graph_props ((hk n).integral_bundle 1)).2.symm)

end Rep

theorem isClosed_allows (x : (s.decor f b).Mark X) (y : (s.decor f b).Mark Y) :
    IsClosed {g | x.Allows y g} :=
  x.rep_valid.isClosed_good y.rep_valid

end OAI.NumberTheory.BSD.Deck.Screen
