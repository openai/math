module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Channel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Return
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Fee cancellation and split detection on channels

An error term lives on the scalar windows of a channel, compatibly
under reductions. For such a family, vanishing after a single fee at
an endpoint suffices for actual vanishing. Similarly, vanishing on
channels of each part of a split edge suffices.

Used to check transport by monochrome subedges, and on monochrome
edges by cleared columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat Surf Patch _root_.CategoryTheory CategoryTheory Limits LegTwist
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (SBase p I))} {rs : List (Cut (STw p I))}
variable {x y i : I} {E D : Cut Seam}


structure Drift (x y : I) (E : Cut Seam) (A : Chart I ⥤ Obj S.P) (t : SBase p I) where
  val ⦃ps : _⦄ (c : S.Channel x y E ps) : A ⟶ (S.pond ps).obj t
  restrict ⦃ps qs : _⦄ (c : S.Channel x y E ps) (k : S.Restr (shallow ps) (shallow qs)) :
    val c ≫ (QSlot.res _ _ _ k.pond).app t = val (c.res k)

variable {S} {A : Chart I ⥤ Obj S.P} {t : SBase p I}


lemma slot_vanish (X) {p₁ p₂ p₃ : Cut (STw p I)}
    {ys zs : List (Cut (STw p I))} {t : STw p I}
    (h : p₁+p₂=p₃) (es : ys = p₁::rs) (et : zs = p₃::rs)
    (hr : QSlot.Regular (S.X X) zs)
    (k : S.Restr zs ys)
    {a : A ⟶ (S.slot X zs).obj t}
    (ea : a ≫ (S.slot X zs).map (homOfLE (le_add_of_nonneg_right p₂.2)) = 0) :
    a ≫ (S.res X k).app t = 0 :=
  QSlot.res_vanish h es et hr (k X) ea

namespace Drift
variable (δ : S.Drift x y E A t)

def Zero := ∀ ⦃ps⦄ (c : S.Channel x y E ps), δ.val c = 0

abbrev water (c : S.Channel x y E ps) : A ⟶ (S.slot 1 (shallow ps)).obj (plain t) :=
  δ.val c ≫ (S.lagoonAt ps t).hom

lemma water_res (c : S.Channel x y E ps) (k : S.Restr (shallow ps) (shallow qs)) :
    δ.water c ≫ (S.res _ k).app (plain t) = δ.water (c.res k) := by
  rw [water,water,Category.assoc, ← res_lagoon k,← Category.assoc,δ.restrict c k]

def Toll (G : Cut (STw p I)) : Prop :=
  ∀ ⦃ps⦄ (c : S.Channel x y E ps) (u) (h : plain t + G.val ≤ u),
    δ.water c ≫ (S.slot 1 (shallow ps)).map
      (homOfLE ((le_add_of_nonneg_right G.2).trans h)) = 0

variable {δ}

lemma toll {G : Cut (STw p I)} (d : Cut (SBase p I)) (hd : STw.plainCut d ≤ G)
    (h : ∀ ⦃ps⦄ (c : S.Channel x y E ps),
      δ.val c ≫ (S.pond ps).map (homOfLE (le_add_of_nonneg_right d.2)) = 0) :
    δ.Toll G := by
  intro ps c u hu
  let f := homOfLE (le_add_of_nonneg_right d.2 : t ≤ t + d.val)
  have le : plain (t+d.val) ≤ u := by
    rw [map_add]
    exact (add_le_add_right (Subtype.coe_le_coe.mpr hd) _).trans hu
  rw [water,Category.assoc]
  change _ ≫ _ ≫ (S.slot 1 (shallow ps)).map
    (homOfLE (plain.monotone' (leOfHom f)) ≫ homOfLE le) = _
  rw [Functor.map_comp, ← map_lagoon_assoc S ps f,← Category.assoc,h,zero_comp]

lemma Toll.chop {G a b : Cut (STw p I)} (h : δ.Toll G) (c : S.Channel x y E ps)
    (eq : a+b=G) (hr : QSlot.Reg (S.slot 1 (shallow ps)) b) :
    δ.water c ≫ (S.slot 1 (shallow ps)).map (homOfLE (le_add_of_nonneg_right a.2)) = 0 := by
  subst G
  let f := homOfLE (le_add_of_nonneg_right b.2 : plain t + a.val ≤ _)
  have := hr.mono_map f le_rfl
  rw [← cancel_mono ((S.slot 1 (shallow ps)).map f),zero_comp,Category.assoc,← Functor.map_comp]
  exact h c _ (add_assoc ..).ge

lemma Toll.zero (hne : x ≠ y) (hc : E.val.Compact) (hi : i ∈ [x,y]) {g}
    (h : δ.Toll (STw.ordPin p i g)) : δ.Zero := by
  intro ps c
  obtain ⟨q,hq,hk⟩ := (c.harbor i hi).exists_here
  obtain ⟨a,b,e,hab,ha⟩ := absorb _ hq g
  let ys : List (Cut (SBase p I)) := [SBase.ordPin p i q,seamCut x y E]
  let zs : List (Cut (SBase p I)) := [SBase.ordPin p i (q+a),seamCut x y E]
  have ek : S.Killed (shallow zs) (edgeCut x y E) :=
    S.killed (List.mem_cons_of_mem _ List.mem_cons_self)
  have qk : S.Killed (shallow zs) (STw.ordPin p i (q+a)) :=
    S.killed List.mem_cons_self
  have cz : S.Channel x y E zs := channel_of hne hc hi ek (qk.moored_here hab)
  have ch := h.chop (a := STw.ordPin p i a) cz (by rw [← map_add,e])
    (S.reg_of_acyclic 1 (S.acyclic_ordPin_pair 1 i ha) qk)
  have k : S.Restr (shallow zs) (shallow ys) := by
    have qk' : S.Killed (shallow ys) (STw.ordPin p i q) := S.killed List.mem_cons_self
    change S.Restr [STw.ordPin p i (q+a),edgeCut x y E] _
    exact S.restr_cons.mpr ⟨qk'.mono ((STw.ordPin _ _).monotone' le_self_add),
      S.restr (fun _ h => List.mem_cons_of_mem _ h)⟩
  have k' : S.Restr (shallow ys) (shallow ps) :=
    S.restr_cons.mpr ⟨hk,S.restr_cons.mpr ⟨c.edge,S.restr_nil _⟩⟩
  have hy : δ.water (cz.res k) = 0 := by
    rw [← water_res δ cz k]
    exact slot_vanish 1 (rs := [edgeCut x y E]) (zs := shallow zs) (p₂ := STw.ordPin p i a)
      (ys := shallow ys) (map_add (STw.ordPin p i) q a).symm rfl rfl
      (S.regular_channel hne hc hi (q+a) 1) k ch
  rw [← cancel_mono (S.lagoonAt ps t).hom, zero_comp]
  change δ.water c = 0
  rw [← water_res δ (cz.res k) k',hy,zero_comp]

lemma zero_net (hne : x ≠ y) (hc : E.val.Compact) (hi : i ∈ [x,y]) (n : ℕ)
    (h : ∀ ⦃ps⦄ (c : S.Channel x y E ps), δ.val c ≫ (S.pond ps).map
      (homOfLE (le_add_of_nonneg_right (n • S.unet.c i).2)) = 0) :
    δ.Zero := by
  let v := Place.finite (ratPlace p)
  let d := (n * Phase.period p : ℝ).toNNReal
  refine Toll.zero hne hc hi (g := WKey.duration v d) (toll (n • S.unet.c i) ?_ h)
  rw [ordPin_duration,map_nsmul,S.plainCut_unet_c,S.nsmul_net_c]
  exact STw.exp_le_width _ _ (by rw [NNReal.coe_natCast]; exact Real.le_coe_toNNReal _)

def Still (δ : S.Drift x y E A t) (D : Cut Seam) :=
  ∀ ⦃ps⦄ (c : S.Channel x y E ps), S.Killed (shallow ps) (edgeCut x y D) → δ.val c = 0

lemma Still.water (h : δ.Still D) (c : S.Channel x y E ps) :
    δ.water c ≫
      (QSlot.res (S.X 1) (shallow ps) (edgeCut x y D :: shallow ps)
        (S.restr (fun _ => List.mem_cons_of_mem _) 1)).app (plain t) = 0 := by
  let qs := seamCut x y D :: ps
  have k : S.Restr (shallow ps) (shallow qs) := S.restr (fun _ => List.mem_cons_of_mem _)
  have z : δ.water (c.res k) = 0 := by
    rw [Drift.water,h (c.res k) (S.killed List.mem_cons_self),zero_comp]
  exact (δ.water_res c k).trans z

lemma zero_pair (hne : x ≠ y) (hc : E.val.Compact)
    {a b : Cut Seam} (hab : a+b=E) (ap : apart a.val b.val)
    (ha : δ.Still a) (hb : δ.Still b) : δ.Zero := by
  have ca := WZone.compact_of_le hc (le_self_add.trans hab.le)
  have cb := WZone.compact_of_le hc (le_add_self.trans hab.le)
  obtain ⟨g,hg⟩ := RefinesPole.exists_costEdges Pole ca cb ap
  have ee : (edgeCut x y b : Cut (STw p I)) + edgeCut x y a = edgeCut x y E := by
    rw [add_comm,←hab]
    exact (map_add (TMap.ofHom (pair x y)).cut a b).symm
  have pay := QSlot.pays_pair ee
    (S.regular_edge_pair 1 hne ca cb ap _ _ (.refl _))
    (S.killed_edge_pair hne ca cb ap hg 1)
  apply Toll.zero hne hc (show y ∈ [x,y] by simp) (g := g)
  intro ps c u hu
  have k : S.Restr [edgeCut x y E] (shallow ps) := S.restr_cons.mpr ⟨c.edge,S.restr_nil _⟩
  exact (pay.res (k 1)).zero_slot (S.restr (fun _ => List.mem_cons_of_mem _) 1)
    (S.restr (fun _ => List.mem_cons_of_mem _) 1) (hb.water c) (ha.water c) u hu

end Drift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
