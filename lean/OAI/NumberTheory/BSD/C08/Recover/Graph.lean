module

public import OAI.NumberTheory.BSD.C03.Transport.Recover
public import OAI.NumberTheory.BSD.Cat.Cyl.ProdMap
public import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.Ultra.Exact
import OAI.NumberTheory.BSD.Cat.Form.PoleDefs

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function
open Filter Topology
open scoped Corr

/-! ## Two-output principle -/

namespace OAI.NumberTheory.BSD.AC.Transport.Link

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B}

variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}
variable {l : P.Link X x} {m : P.Link Y y} {n : P.Link Z z}
variable {U : ∀ i, (X i).Cut} {a : x.Cut} {V : ∀ i, (Y i).Cut} {b : y.Cut}

theorem Recover.via_eq {U' : ∀ i, (X i).Cut} {a' : x.Cut}
    (h : l.Recover U a) (e : ∀ i, U i = U' i) (f : a = a') :
    l.Recover U' a' :=
  f ▸ (funext e) ▸ h

theorem recover_of_below (rel : l.fiber.relCut U a)
    (all : ∀ i, (X i).Good (U i))
    (low : ∀ r < x.price a, ∀ᶠ i in u, r < (X i).price (U i)) :
    l.Recover U a := by
  change _ = a at rel
  subst a
  refine ⟨all, rfl, (l.upper U _ (fun _ hr =>
    (low _ hr).mono fun i h => ⟨all i, h.le⟩)).1, tendsto_order.2 ⟨low, fun r hr => ?_⟩⟩
  exact (l.eventually_price_lt U (fun _ => hr)).mono fun i h => h (all i)

private theorem left (rl : l.fiber.relCut U a) (rm : m.fiber.relCut V b)
    (gl : ∀ i, (X i).Good (U i)) (gm : ∀ i, (Y i).Good (V i))
    (low : ∀ r < x.price a + y.price b,
      ∀ᶠ i in u, r < (X i).price (U i) + (Y i).price (V i)) :
    l.Recover U a := by
  change _ = b at rm
  subst b
  refine recover_of_below rl gl (fun r hr => ?_)
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_sub_iff_add_lt'.mpr
    (add_lt_add_left hr (y.price (m.fiber.cut V))))
  filter_upwards [low _ (lt_sub_iff_add_lt'.mp hs'),
    m.eventually_price_lt V (fun _ => hs)] with i hl hu
  exact lt_of_add_lt_add_right (hl.trans (add_lt_add_right (hu (gm i)) _))

/-- Two-output criterion: a lower bound tending to at least the sum
of the limit prices suffices. -/
theorem recover_pair (rl : l.fiber.relCut U a) (rm : m.fiber.relCut V b)
    (gl : ∀ i, (X i).Good (U i)) (gm : ∀ i, (Y i).Good (V i))
    {s : ι → ℝ} {c : ℝ} (ht : Tendsto s u (𝓝 c))
    (low : ∀ i, s i ≤ (X i).price (U i) + (Y i).price (V i))
    (high : x.price a + y.price b ≤ c) :
    l.Recover U a ∧ m.Recover V b := by
  refine ⟨left rl rm gl gm (fun r hr => ?_), left rm rl gm gl (fun r hr => ?_)⟩
  · exact (ht.eventually (lt_mem_nhds (hr.trans_le high))).mono fun i h =>
      h.trans_le (low i)
  · rw [add_comm] at hr
    filter_upwards [ht.eventually (lt_mem_nhds (hr.trans_le high))] with i h
    rw [add_comm]
    exact h.trans_le (low i)

namespace Recover

section
variable {U' : ∀ i, (X i).Cut} {a' : x.Cut}

theorem inf_sup (h : l.Recover U a) (h' : l.Recover U' a')
    (p : x.price (a ⊓ a') + x.price (a ⊔ a') ≤ x.price a + x.price a') :
    l.Recover (fun i => U i ⊓ U' i) (a ⊓ a') ∧
    l.Recover (fun i => U i ⊔ U' i) (a ⊔ a') :=
  recover_pair (h.rel.inf h'.rel) (h.rel.sup h'.rel)
    (fun i => (h.all i).inf (h'.all i)) (fun i => (h.all i).sup (h'.all i))
    (h.tendsto.add h'.tendsto)
    (fun i => ((X i).price_super (h.all i) (h'.all i)).trans_eq (add_comm ..))
    p

theorem inf (h : l.Recover U a) (h' : l.Recover U' a')
    (p : x.price a + x.price a' = x.price (a ⊓ a') + x.price (a ⊔ a')) :
    l.Recover (fun i => U i ⊓ U' i) (a ⊓ a') :=
  (h.inf_sup h' p.ge).1

theorem sup (h : l.Recover U a) (h' : l.Recover U' a')
    (p : x.price a + x.price a' = x.price (a ⊓ a') + x.price (a ⊔ a')) :
    l.Recover (fun i => U i ⊔ U' i) (a ⊔ a') :=
  (h.inf_sup h' p.ge).2

end

/-- Split a cut along a left exact pair. Only need left exactness
termwise, and only need links on the fibers. -/
theorem split {F : ∀ i, X i ⟶ᵦ Y i} {G : ∀ i, Y i ⟶ᵦ Z i}
    (h : m.Recover V b)
    {f : x.fiber ⟶ₒ y.fiber} {g : y.fiber ⟶ₒ z.fiber}
    (hf : l.fiber.relHom m.fiber (fun i => (F i).fiber) f)
    (hg : m.fiber.relHom n.fiber (fun i => (G i).fiber) g)
    (hs : ∀ i, (F i).obj.LExact (G i).obj)
    (p : x.price (f.comap b) + z.price (g.map b) ≤ y.price b) :
    l.Recover (fun i => (F i).fiber.comap (V i)) (f.comap b) ∧
    n.Recover (fun i => (G i).fiber.map (V i)) (g.map b) :=
  recover_pair (hf.comap h.rel) (hg.map h.rel)
    (fun i => (h.all i).comap (F i)) (fun i => (h.all i).map (G i))
    h.tendsto (fun i => (F i).price_split (G i) (hs i) (h.all i)) p

end Recover

end OAI.NumberTheory.BSD.AC.Transport.Link

namespace OAI.NumberTheory.BSD.AC.Transport.Link

/-! ## Two relation identities -/

section
variable {C : Stage} {X Y : C.Obj}
variable (R : Corr X Y) (a : X.Cut) (b : Y.Cut)

private theorem fst_inf : (X.fst Y).map (R.cut ⊓ a.prod b) = a ⊓ R.comap b := by
  ext x
  simp only [Hom.mem_map, Cut.mem_inf, Corr.mem_comap]
  constructor
  · rintro ⟨p, ⟨hr,ha,hb⟩, rfl⟩; exact ⟨ha,p.2,hb,hr⟩
  · rintro ⟨ha,y,hb,hr⟩; exact ⟨(x,y), ⟨hr,ha,hb⟩, rfl⟩

private theorem inr_sup : (X.inr Y).comap (R.cut ⊔ a.prod b) = R.map a ⊔ b := by
  ext y
  simp only [Hom.mem_comap, Cut.mem_sup, Corr.mem_map]
  constructor
  · rintro ⟨p, hr, q, ⟨ha,hb⟩, e⟩
    have e₁ : p.1 + q.1 = 0 := congrArg Prod.fst e
    have : p.1 ∈ a := (eq_neg_of_add_eq_zero_left e₁).symm ▸ a.neg_mem ha
    exact ⟨p.2, ⟨_,this,hr⟩, q.2,hb, congrArg Prod.snd e⟩
  · rintro ⟨y₁,⟨x,ha,hr⟩,y₂,hb,rfl⟩
    exact ⟨(x,y₁),hr,(-x,y₂),⟨a.neg_mem ha,hb⟩, Prod.ext (add_neg_cancel _) rfl⟩

variable (f : X ⟶ₒ Y)

private theorem fst_sup : (X.fst Y).map (f.corr.cut ⊔ a.prod b) = ⊤ := by
  rw [Hom.map_sup, ← Corr.dom_def, f.corr_dom, top_sup_eq]

private theorem inr_inf : (X.inr Y).comap (f.corr.cut ⊓ a.prod b) = ⊥ := by
  rw [Hom.comap_inf, ← Corr.indet_def, f.corr_indet, bot_inf_eq]

end

/-! ## Equality through a chain of three inequalities -/

section

private theorem cycle {a i j b c : ℝ}
    (hp : a ≤ i + j) (hi : i ≤ b) (hj : j ≤ c) (hs : b + c ≤ a) :
    i + j ≤ a ∧ b ≤ i ∧ c ≤ j := by
  have he := hs.trans hp
  exact ⟨(add_le_add hi hj).trans hs,
    le_of_add_le_add_right (he.trans (add_le_add le_rfl hj)),
    le_of_add_le_add_left (he.trans (add_le_add hi le_rfl))⟩

variable {B : AC} (x y : B.Bundle)

private noncomputable def spent (U : (x ×ᵦ y).Cut) : ℝ :=
  y.price ((x.fiber.inr y.fiber).comap U) + x.price ((x.fiber.fst y.fiber).map U)

variable {x y} (f : x ⟶ᵦ y)

private theorem good_graph : (x ×ᵦ y).Good f.fiber.corr.cut :=
  f.integral.paid.good_graph

private theorem price_graph : (x ×ᵦ y).price f.fiber.corr.cut = x.mass :=
  WithBot.coe_eq_coe.mp ((good_graph f).deg_eq.symm.trans
    ((x.integral_iff_graph y f.fiber).mp f.integral))

private theorem budget {a : x.Cut} {b : y.Cut}
    (ha : x.Good a) (hb : y.Good b)
    (eq : x.price a + y.price b = x.price (a ⊓ f.fiber.comap b) + y.price (f.fiber.map a ⊔ b)) :
    let L := f.fiber.corr.cut
    let M := a.prod b
    let d := (x ×ᵦ y).price
    d (L ⊓ M) + d (L ⊔ M) ≤ d L + d M ∧
    spent x y (L ⊓ M) ≤ d (L ⊓ M) ∧ spent x y (L ⊔ M) ≤ d (L ⊔ M) := by
  dsimp only
  apply cycle
  · exact ((x ×ᵦ y).price_super (good_graph f) (ha.prod hb)).trans_eq (add_comm ..)
  · exact (x.inr y).price_split (x.fst y) (x.inr_short y).lexact
      ((good_graph f).inf (ha.prod hb))
  · exact (x.inr y).price_split (x.fst y) (x.inr_short y).lexact
      ((good_graph f).sup (ha.prod hb))
  · unfold spent
    rw [inr_inf, fst_inf, inr_sup, fst_sup, price_graph, Bundle.price_prod x y ha hb, eq,
      Bundle.price_top, Bundle.price_bot, zero_add, Hom.corr_map, Hom.corr_comap,
      ← add_assoc, add_comm _ x.mass]

end

/-! ## Recovery of graphs -/

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B}

variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}
variable {l : P.Link X x} {m : P.Link Y y} {n : P.Link Z z}
variable {U : ∀ i, (X i).Cut} {a : x.Cut} {V : ∀ i, (Y i).Cut} {b : y.Cut}

/-- A family of (not necessarily functional) relations recovers an arrow. -/
abbrev RecGraph (l : P.Link X x) (m : P.Link Y y)
    (F : ∀ i, (X i).fiber.Corr (Y i).fiber) (f : x ⟶ᵦ y) : Prop :=
  (l.prod m).Recover (fun i => (F i).cut) f.fiber.graph

variable {F : ∀ i, (X i).fiber.Corr (Y i).fiber} {f : x ⟶ᵦ y}

theorem recGraph_iff : l.RecGraph m F f ↔
    (l.prod m).Recover (fun i => (F i).cut) f.fiber.corr.cut := .rfl

theorem RecGraph.rec (h : l.RecGraph m F f) :
    (l.prod m).Recover (fun i => (F i).cut) f.fiber.corr.cut :=
  h

theorem recGraph_of_rel (l : P.Link X x) (m : P.Link Y y)
    {g : ∀ i, X i ⟶ᵦ Y i}
    (hg : l.relHom m g f) :
    l.RecGraph m (fun i => (g i).fiber.corr) f := by
  change (l.prod m).Recover (fun i => (g i).fiber.corr.cut) f.fiber.corr.cut
  refine ⟨fun i => good_graph _, hg.fiber.graph, good_graph _, ?_⟩
  simp_rw [price_graph]
  exact l.tendsto_mass

private theorem Recover.splitProd {M g} (hg : (l.prod m).Recover M g)
    (p : spent x y g ≤ (x ×ᵦ y).price g) :
    m.Recover (fun i => ((X i).fiber.inr (Y i).fiber).comap (M i))
      ((x.fiber.inr y.fiber).comap g) ∧
    l.Recover (fun i => ((X i).fiber.fst (Y i).fiber).map (M i))
      ((x.fiber.fst y.fiber).map g) :=
  hg.split (F := fun i => (X i).inr (Y i)) (G := fun i => (X i).fst (Y i))
    (l.fiber.rel_inr m.fiber) (l.fiber.rel_fst m.fiber)
    (fun i => ((X i).inr_short (Y i)).lexact) p

namespace RecGraph

theorem pushPull (hf : l.RecGraph m F f) (ha : l.Recover U a) (hb : m.Recover V b)
    (eq : x.price a + y.price b = x.price (a ⊓ f.fiber.comap b) + y.price (f.fiber.map a ⊔ b)) :
    l.Recover (fun i => U i ⊓ (F i).comap (V i)) (a ⊓ f.fiber.comap b) ∧
    m.Recover (fun i => (F i).map (U i) ⊔ V i) (f.fiber.map a ⊔ b) := by
  obtain ⟨p,pi,pj⟩ := budget f ha.good hb.good eq
  obtain ⟨hi,hj⟩ := hf.rec.inf_sup (ha.prod hb) p
  constructor
  · exact (hi.splitProd pi).2.via_eq (fun i => fst_inf ..) (by rw [fst_inf, Hom.corr_comap])
  · exact (hj.splitProd pj).1.via_eq (fun i => inr_sup ..) (by rw [inr_sup, Hom.corr_map])

theorem kernelMap (hf : l.RecGraph m F f) (ha : l.Recover U a)
    (eq : x.price a = x.price (a ⊓ f.fiber.ker) + y.price (f.fiber.map a)) :
    l.Recover (fun i => U i ⊓ (F i).ker) (a ⊓ f.fiber.ker) ∧
    m.Recover (fun i => (F i).map (U i)) (f.fiber.map a) := by
  obtain ⟨h,k⟩ := hf.pushPull ha m.recover_bot (by simpa)
  exact ⟨h, k.via_eq (fun i => sup_bot_eq _) (sup_bot_eq _)⟩

theorem map (hf : l.RecGraph m F f) (ha : l.Recover U a)
    (eq : x.price a = x.price (a ⊓ f.fiber.ker) + y.price (f.fiber.map a)) :
    m.Recover (fun i => (F i).map (U i)) (f.fiber.map a) :=
  (hf.kernelMap ha eq).2

theorem comapRange (hf : l.RecGraph m F f) (hb : m.Recover V b)
    (eq : x.mass + y.price b = x.price (f.fiber.comap b) + y.price (f.fiber.range ⊔ b)) :
    l.Recover (fun i => (F i).comap (V i)) (f.fiber.comap b) ∧
    m.Recover (fun i => (F i).range ⊔ V i) (f.fiber.range ⊔ b) := by
  obtain ⟨h,k⟩ := hf.pushPull l.recover_top hb (by simpa)
  exact ⟨h.via_eq (fun i => top_inf_eq _) (top_inf_eq _), k⟩

theorem comap (hf : l.RecGraph m F f) (hb : m.Recover V b)
    (eq : x.mass + y.price b = x.price (f.fiber.comap b) + y.price (f.fiber.range ⊔ b)) :
    l.Recover (fun i => (F i).comap (V i)) (f.fiber.comap b) :=
  (hf.comapRange hb eq).1

theorem map_of_strict (hf : l.RecGraph m F f) (ha : l.Recover U a)
    (hs : f.IsStrict) (hi : Injective f.obj) :
    m.Recover (fun i => (F i).map (U i)) (f.fiber.map a) := by
  apply hf.map ha
  rw [Hom.ker_eq_bot.mpr (f.injective_iff.mpr hi), inf_bot_eq, Bundle.price_bot,
      zero_add, f.price_map hs hi]

theorem comap_of_surjective (hf : l.RecGraph m F f) (hb : m.Recover V b)
    (hs : Surjective f.obj) :
    l.Recover (fun i => (F i).comap (V i)) (f.fiber.comap b) := by
  apply hf.comap hb
  rw [f.price_comap hs hb.good, (f.isStrict_of_surjective hs).mass_eq,
    Hom.range_eq_top.mpr (f.surjective_fiber hs), top_sup_eq]
  exact add_right_comm ..

theorem ker (hf : l.RecGraph m F f) (hs : f.IsStrict) :
    l.Recover (fun i => (F i).ker) f.fiber.ker := by
  simpa using hf.comap m.recover_bot (by simpa using hs.mass_eq)

theorem range (hf : l.RecGraph m F f) (hs : f.IsStrict) :
    m.Recover (fun i => (F i).range) f.fiber.range := by
  simpa using hf.map l.recover_top (by simpa using hs.mass_eq)

end RecGraph

namespace Recover

variable {g : ∀ i, X i ⟶ᵦ Y i}

theorem pushPull (ha : l.Recover U a) (hb : m.Recover V b) (hg : l.relHom m g f)
    (eq : x.price a + y.price b = x.price (a ⊓ f.fiber.comap b) + y.price (f.fiber.map a ⊔ b)) :
    l.Recover (fun i => U i ⊓ (g i).fiber.comap (V i)) (a ⊓ f.fiber.comap b) ∧
    m.Recover (fun i => (g i).fiber.map (U i) ⊔ V i) (f.fiber.map a ⊔ b) := by
  obtain ⟨h,k⟩ := (recGraph_of_rel _ _ hg).pushPull ha hb eq
  exact ⟨h.via_eq (fun i => by rw [Hom.corr_comap]) rfl,
    k.via_eq (fun i => by rw [Hom.corr_map]) rfl⟩

theorem map (ha : l.Recover U a) (hg : l.relHom m g f)
    (eq : x.price a = x.price (a ⊓ f.fiber.ker) + y.price (f.fiber.map a)) :
    m.Recover (fun i => (g i).fiber.map (U i)) (f.fiber.map a) :=
  ((recGraph_of_rel _ _ hg).map ha eq).via_eq (fun _ => Hom.corr_map ..) rfl

theorem comap (hb : m.Recover V b) (hg : l.relHom m g f)
    (eq : x.mass + y.price b = x.price (f.fiber.comap b) + y.price (f.fiber.range ⊔ b)) :
    l.Recover (fun i => (g i).fiber.comap (V i)) (f.fiber.comap b) :=
  ((recGraph_of_rel _ _ hg).comap hb eq).via_eq (fun _ => Hom.corr_comap ..) rfl

theorem map_of_strict (ha : l.Recover U a) (hg : l.relHom m g f)
    (hs : f.IsStrict) (hi : Injective f.obj) :
    m.Recover (fun i => (g i).fiber.map (U i)) (f.fiber.map a) :=
  ((recGraph_of_rel _ _ hg).map_of_strict ha hs hi).via_eq (fun _ => Hom.corr_map ..) rfl

theorem comap_of_surjective (hb : m.Recover V b) (hg : l.relHom m g f)
    (hs : Surjective f.obj) :
    l.Recover (fun i => (g i).fiber.comap (V i)) (f.fiber.comap b) :=
  ((recGraph_of_rel _ _ hg).comap_of_surjective hb hs).via_eq (fun _ => Hom.corr_comap ..) rfl

end Recover
end OAI.NumberTheory.BSD.AC.Transport.Link

/-! ## Operations on graphs -/

namespace OAI.NumberTheory.BSD.AC.Transport.Link

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B}
variable {X Y Z W : ∀ i, (A i).Bundle} {x y z w : B.Bundle}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z) (p : P.Link W w)

theorem recGraph_diag :
    l.RecGraph l (fun i => Corr.diag (X i).fiber) x.id :=
  recGraph_of_rel _ _ l.rel_id

theorem recGraph_zero :
    l.RecGraph m (fun _ => 0) 0 :=
  recGraph_of_rel _ _ (l.rel_zero m)

private noncomputable def riffle {A : AC} (x y z w : A.Bundle) :
    (x ×ᵦ z) ×ᵦ (y ×ᵦ w) ⟶ᵦ (x ×ᵦ y) ×ᵦ (z ×ᵦ w) :=
  ((x.fst z).prodMap (y.fst w)).prod ((x.snd z).prodMap (y.snd w))

private theorem rel_riffle :
    ((l.prod n).prod (m.prod p)).relHom ((l.prod m).prod (n.prod p))
      (fun _ => riffle _ _ _ _) (riffle _ _ _ _) :=
  ((l.rel_fst n).prodMap (m.rel_fst p)).prod ((l.rel_snd n).prodMap (m.rel_snd p))

private theorem surj_riffle {A : AC} (x y z w : A.Bundle) :
    Surjective (riffle x y z w).obj :=
  fun v => ⟨((v.1.1,v.2.1),(v.1.2,v.2.2)), rfl⟩

variable {l m n p}
variable {F : ∀ i, (X i).fiber.Corr (Y i).fiber} {f : x ⟶ᵦ y}

namespace RecGraph

theorem prodMap {G : ∀ i, (Z i).fiber.Corr (W i).fiber} {g : z ⟶ᵦ w}
    (hf : l.RecGraph m F f) (hg : n.RecGraph p G g) :
    (l.prod n).RecGraph (m.prod p) (fun i => (F i).prodMap (G i)) (f.prodMap g) := by
  rw [recGraph_iff, Bundle.Hom.prodMap_fiber, Corr.corr_prodMap]
  exact (hf.rec.prod hg.rec).comap_of_surjective (rel_riffle ..) (surj_riffle _ _ _ _)

theorem trans {G : ∀ i, (Y i).fiber.Corr (Z i).fiber} {g : y ⟶ᵦ z}
    (hf : l.RecGraph m F f) (hg : m.RecGraph n G g) :
    l.RecGraph n (fun i => F i ;;ₒ G i) (g ∘ᵦ f) := by
  have gm : (g ∘ᵦ f).fiber.corr.cut =
      (x.id.prodMap g).fiber.map f.fiber.corr.cut := by
    rw [Bundle.Hom.comp_fiber, Corr.corr_comp, Corr.trans_cut, ← Hom.corr_map,
      Bundle.Hom.prodMap_fiber, Corr.corr_prodMap]
    rfl
  have gk : f.fiber.corr.cut ⊓ (x.id.prodMap g).fiber.ker = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨h,hk⟩
    change f.fiber v.1 = v.2 at h
    have hv : v.1 = 0 := congrArg Prod.fst hk
    rw [hv, _root_.map_zero] at h
    exact Prod.ext hv h.symm
  rw [recGraph_iff, gm]
  rw [funext (fun i => Corr.trans_cut (F i) (G i))]
  apply (l.recGraph_diag.prodMap hg).map hf.rec
  rw [gk, ← gm, Bundle.price_bot, zero_add, price_graph, price_graph]

theorem neg (hf : l.RecGraph m F f) :
    l.RecGraph m (fun i => -F i) (-f) := by
  simp_rw [Corr.neg_def]
  exact hf.trans (recGraph_of_rel _ _ m.rel_id.neg)

theorem add {G : ∀ i, (X i).fiber.Corr (Y i).fiber} {g : x ⟶ᵦ y}
    (hf : l.RecGraph m F f) (hg : l.RecGraph m G g) :
    l.RecGraph m (fun i => F i + G i) (f + g) := by
  simp_rw [Corr.add_def]
  have ha := recGraph_of_rel _ _ (l.rel_id.prod l.rel_id)
  have hb := recGraph_of_rel _ _ ((m.rel_fst m).add (m.rel_snd m))
  exact ha.trans ((hf.prodMap hg).trans hb)

theorem sum {α} (s : Finset α)
    (F : α → ∀ i, (X i).fiber.Corr (Y i).fiber) (f : α → (x ⟶ᵦ y))
    (hf : ∀ a ∈ s, l.RecGraph m (F a) (f a)) :
    l.RecGraph m (fun i => ∑ a ∈ s, F a i) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact l.recGraph_zero m
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self ..)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem via_eq {F' : ∀ i, (X i).fiber.Corr (Y i).fiber} {f' : x ⟶ᵦ y}
    (hf : l.RecGraph m F f) (h : ∀ i, F i = F' i) (e : f = f') :
    l.RecGraph m F' f' :=
  e ▸ (funext h) ▸ hf

theorem relink (hf : l.RecGraph m F f) (a : x ≅ᵦ z) (b : y ≅ᵦ w)
    {g : z ⟶ᵦ w} (h : b.hom ∘ᵦ f = g ∘ᵦ a.hom) :
    (l.relink a).RecGraph (m.relink b) F g :=
  let ha := recGraph_of_rel _ _ (l.rel_relink a).symm.hom
  let hb := recGraph_of_rel _ _ (m.rel_relink b).hom
  (ha.trans (hf.trans hb)).via_eq
    (fun i => by simp; exact (Corr.diag_trans _).trans (Corr.trans_diag (F i)))
    (by rw [h, Bundle.Hom.comp_assoc, a.hom_symm_hom, Bundle.Hom.comp_id])

theorem pre (hf : l.RecGraph m F f) (a : ∀ i, Z i ≅ᵦ X i) (b : ∀ i, W i ≅ᵦ Y i)
    {G : ∀ i, (Z i).fiber.Corr (W i).fiber}
    (h : ∀ i, ((a i).fiber.hom.corr ;;ₒ F i ;;ₒ (b i).fiber.symm.hom.corr) = G i) :
    (l.pre a).RecGraph (m.pre b) G f := by
  have ha := recGraph_of_rel _ _ (l.rel_pre a).hom
  have hb := recGraph_of_rel _ _ (m.rel_pre b).symm.hom
  exact (ha.trans (hf.trans hb)).via_eq h (by simp)

end RecGraph
end OAI.NumberTheory.BSD.AC.Transport.Link
