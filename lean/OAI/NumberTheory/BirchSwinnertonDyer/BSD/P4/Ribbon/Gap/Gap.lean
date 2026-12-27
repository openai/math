module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Notch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.PrismBandSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.MirrorBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpLat

/-!
# Centered boxes with gaps

When all spokes have room at the walls, we can forward an inside/outside
request on each leaf, and the corresponding interval projector at
critical width runs the requested split by testing its action on restrictions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon
open Depth RankCat P5 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rack PF

namespace Gap

variable {C : Context} {X : Ribbon} {p : Nat.Primes} {k l : ℝ}

open P2 SharedCat

def region (X : Ribbon) (j : ℝ) (s : Set ℝ) : Rays.Times :=
  {t | t j - t X.star.root ∈ s}

lemma region_sector {j : ℝ} (hj : j ∈ X.leaves) {s : Set ℝ} (hs : s.OrdConnected) :
    IsSector X.star.face (region X j s) :=
  (BoxSector.interval (X.mem_leaves.mp hj).1 X.star.root_mem hs).isSector

/-- Sector action on ribbon. -/
abbrev prism (hx : X.Valid C) (hp : X.ShortAt p) (k l : ℝ) :
    SectorProj X.star.face (X.bandObj C (port p k l)) :=
  hx.bandPrism hp k l

@[reassoc]
lemma map_prism {Y : Ribbon} (h : X.Restrict Y) (hx : X.Valid C) (hy : Y.Valid C)
    (hp : X.ShortAt p) (hq : Y.ShortAt p) (k l : ℝ)
    {s} (hs : IsSector X.star.face s) :
    (prism hx hp k l).cut s ≫ bandRes C X Y (port p k l) =
    bandRes C X Y (port p k l) ≫ (prism hy hq k l).cut s := by
  rw [(h.tight hx hy _).bandRes_eq]
  exact (hx.chromatic_restrict hy h hs p).app ..

variable (hx : X.Valid C) (hc : X.Critical) (hp : X.ShortAt p) (k l : ℝ)

lemma through (hx : X.Valid C) (hc : X.Critical) (v) :
    Coincide C X.pane X v := hc.mirror v ▸ hx.mirror_coincide v

/-- Conjugate action on pane. -/
def q (s : Rays.Times) : End (X.pane.bandObj C (port p k l)) :=
  (eqToIso ((through hx hc _).obj _)).symm.conj ((prism hx hp k l).cut s)

lemma q_compl {s} (hs : IsSector X.star.face s) :
    q hx hc hp k l sᶜ = 𝟙 _ - q hx hc hp k l s := by
  simp only [q,(prism hx hp k l).compl hs, Iso.conj_apply,
    Preadditive.sub_comp,Preadditive.comp_sub,SectorProj.univ,Category.id_comp, Iso.inv_hom_id]

@[reassoc]
lemma q_through (s) :
    (q hx hc hp k l s : X.pane.bandObj C (port p k l) ⟶ _) ≫
      bandRes C X.pane X (port p k l) =
    bandRes C X.pane X (port p k l) ≫ (prism hx hp k l).cut s := by
  rw [(through hx hc _).eq,q, Iso.conj_apply]
  simp

abbrev shard (S : Set ℝ) (hx : X.Valid C) (hc : X.Critical) :
    (X.keep S).Valid C := hx.keep _ (hc.passive hx)

@[reassoc]
lemma q_keep (S : Set ℝ) {s} (hs : IsSector (X.keep S).star.face s) :
    (q hx hc hp k l s : X.pane.bandObj C (port p k l) ⟶ _) ≫
      bandRes C X.pane (X.keep S) (port p k l) =
    bandRes C X.pane (X.keep S) (port p k l) ≫
      (prism (shard S hx hc) (hp.keep _) k l).cut s := by
  have a : Coincide C X.pane (X.keep S) _ :=
    through (shard S hx hc) (hc.keep S) (port p k l).v
  have b : Coincide C (X.keep S) X (port p k l).v :=
    .of_mirror ((Restrict.keep X S).link (shard S hx hc) hx)
      (((hc.keep S).mirror _).trans (hc.mirror _).symm)

  have := b.iso (port p k l)
  rw [← cancel_mono (bandRes C (X.keep S) X (port p k l)),Category.assoc,
    a.tight.comp _ b.tight,q_through,Category.assoc,
    map_prism (Restrict.keep ..) (hy := hx) (hq := hp) (hs := hs),a.tight.comp_assoc _ b.tight]

lemma miss {j : ℝ} {s : Set ℝ}
    (u : (X.keep {j}).Solo C j)
    (g : (X.star.spoke j).Gapped s)
    {t} (ht : IsSector (X.keep {j}).star.face t)
    (d : Disjoint t (region X j s)) :
    (q hx hc hp k l t ≫ bandRes C X.pane (X.keep {j}) (port p k l)) ≫
      bandRes C (X.keep {j}) ((X.keep {j}).oar g.slice) (port p k l) = 0 := by
  let Y := (X.keep {j}).oar g.slice
  have hy : Y.Valid C := u.oar_valid g.le ((u.valid.spoke u.mem).slice g)
  have sy := (u.oar_shrink g.le).shortAt (hp.keep _)
  have kill : (prism hy sy k l).cut t = 0 := by
    apply hy.bandPrism_supported sy k l ht
    apply d.mono_right
    intro x m
    exact g.times (Y.mem_times.mp m j u.mem)
  rw [q_keep (hs := ht),Category.assoc,
    map_prism (u.oar_shrink g.le).ret u.valid hy (hp.keep _) sy k l ht,kill]
  simp

lemma empty_flush (h : X.Valid C) (c : X.Critical) (z) :
    flush h z = 𝟙 _ := by
  have e := (show X.Plump from c.target.le).inc_flush h (c.passive h) z
  rwa [c.mirror,bandRes_self (h.pane (c.passive h)),Category.id_comp] at e

lemma request (a : X.coeff = 1) (j : X.LeafIndex) {s : Set ℝ} (hs : s.OrdConnected)
    (g : (X.star.spoke j).Gapped s)
    (G : Cut Pole)
    (gd : Guards (.ofSeam g.slice.seam) (.ofSeam g.compl.slice.seam) G.val)
    (away : apart G.val (Pole.atBase (port p k l).v)) :
    ∃ w : Current C X.pane (port p k l),
      w.X = X.keep {j.val} ∧ w.j = j ∧ w.gain = G ∧
      w.wave = q hx hc hp k l (region X j s) := by
  let V := X.keep {j.val}
  have u : V.Solo C j := Pour.solo hx hc.target.le a j
  have ht : IsSector V.star.face (region X j s) := region_sector u.mem hs
  have v := hx.spoke j.property
  have A := u.oar_valid g.le (v.slice g)
  refine ⟨⟨V,_,u,rfl,(hc _ j.property).ge,
    q hx hc hp k l (region X j s) ≫ bandRes C X.pane V _,_,_,
    u.oar_shrink g.le,u.oar_shrink g.compl.le,A,
    u.oar_valid g.compl.le (v.slice _),?_,
    miss hx hc hp k l u g.compl ht disjoint_compl_right,G,
    ⟨g.sum v,g.apart v,gd,fun x => (away x).imp_right fun e =>
      by simp [Zone.mark,stud,e]⟩⟩,rfl,rfl,rfl,?_⟩
  · have m := miss hx hc hp k l u g ht.compl disjoint_compl_left
    rw [q_compl hx hc hp k l (region_sector j.property hs),
      Preadditive.sub_comp,Category.id_comp,Preadditive.sub_comp,
      sub_eq_zero] at m
    rw [← m]
    exact (through u.valid (hc.keep _) _).tight.comp _
      ((u.oar_shrink g.le).ret.tight u.valid A _)
  · rw [Current.wave, Category.assoc]
    change _ ≫ flush u.valid _ = _
    rw [empty_flush u.valid (hc.keep _),Category.comp_id]


variable {w : ℝ → Set ℝ}

lemma rootBox_iInter (X : Ribbon) (w) :
    X.rootBox w = ⋂ j : X.LeafIndex, region X j (w j) := by
  ext
  simp [region,rootBox,LeafIndex]

lemma sector (h : ∀ j, (w j).OrdConnected) :
    IsSector X.star.face (X.rootBox w) := by
  rw [rootBox_iInter]
  exact .iInter (fun j => region_sector j.property (h _))


lemma product (h : ∀ j, (w j).OrdConnected) :
    q hx hc hp k l (X.rootBox w) =
    nprod Finset.univ (fun j : X.LeafIndex => q hx hc hp k l (region X j (w j))) := by
  classical
  simp only [q, ← map_nprod]
  apply congrArg
  let P := prism hx hp k l
  let s (j : X.LeafIndex) := region X j (w j)
  have hs j : IsSector X.star.face (s j) := region_sector j.property (h _)
  have f (L : List X.LeafIndex) :
      P.cut (⋂ j ∈ L.toFinset, s j) =
      List.prod (α := End _) (L.map (fun j => P.cut (s j))) := by
    induction L with
    | nil =>
      simpa using P.univ
    | cons j L ih =>
      rw [List.toFinset_cons, Finset.set_biInter_insert, Set.inter_comm,
        P.inter (.biInter (fun j _ => hs j)) (hs j), ih]
      rfl
  rw [rootBox_iInter]
  simpa [nprod,P,s] using f Finset.univ.toList


end Gap

namespace Gap

open P2 SharedCat

variable {I : Type} {C : Context} {u : I → ℝ} {X : I → Ribbon}
variable {p : I → Nat.Primes} {k l : I → ℝ} {w : I → ℝ → Set ℝ}

variable (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))

lemma subQ_critical
    (hc : ∀ i, (X i).Critical)
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (hw : ∀ i j, (w i j).OrdConnected)
    (gap : ∀ i (j : (X i).LeafIndex), ((X i).star.spoke j).Gapped (w i j)) :
    SubQ u (fun i => (prism (hx.valid i) (hp i) (k i) (l i)).cut ((X i).rootBox (w i))) := by
  have h := hx.comp (fun a : (i : I) × (X i).LeafIndex => a.1)
  have s := h.spoke (x := fun a => a.2.val) (fun a => a.2.property)
  obtain ⟨G,c,r⟩ := s.guard_slice (fun a => p a.1) (fun a => gap a.1 a.2)
    (fun a => hp _ _ a.2.property)
  let g i j : Cut Pole := ⟨G ⟨i,j⟩,(r _).1.nonneg⟩
  choose v eX ej eg eq using fun i j =>
    request (hx.valid i) (hc i) (hp i) (k i) (l i) (hx.scalar i) j (hw i j) (gap i j)
      (g i j) (r ⟨i,j⟩).1 (r ⟨i,j⟩).2
  have e : Eddy u v := by
    refine ⟨hz,hx.board,hx.pane,leaf_card hx,?_,?_,?_⟩
    · intro i; simp only [ej]; exact Subtype.val_injective
    · simp only [eX]; exact (h.keep _).toGeo
    · simp only [eg]; exact c.pole_mass
  have b := e.wave
  simp only [eq] at b
  have t i := through (hx.valid i) (hc i) (port (p i) (k i) (l i)).v
  exact (b.congr (fun i => (product _ _ _ _ _ (hw i)).symm)).shift_band t t
    (fun _ => q_through ..)

lemma subQ_gap
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (hw : ∀ i j, (w i j).OrdConnected)
    (gap : ∀ i (j : (X i).LeafIndex), ((X i).star.spoke j).Gapped (w i j)) :
    SubQ u (fun i => (prism (hx.valid i) (hp i) (k i) (l i)).cut ((X i).rootBox (w i))) := by
  let v i := (port (p i) (k i) (l i)).v
  have hy := hx.adjust (Skinny.size_spare _ v)
  have r i := (Reset.adjust (X i) (v i).spare).symm
  have t i := (r i).coincide (hy.valid i) (hx.valid i)
  refine (subQ_critical hy hp (fun _ => critical_adjust _ _) hz hw gap).shift_band t t fun i => ?_
  rw [(t i).tight.bandRes_eq]
  exact ((hy.valid i).chromatic_reset (hx.valid i) (r i) (sector (hw i)) (hp i)).app ..


end Gap
namespace Gap

/-! ## Removing the gap hypothesis -/

variable {C : Context}

lemma error {X Y : Ribbon} {p : Nat.Primes}
    (hx : X.Valid C) (hy : Y.Valid C) (hp : X.ShortAt p) (k l : ℝ)
    {s b} (hs : IsSector X.star.face s) (hb : IsSector X.star.face b)
    (c : X.Clip Y bᶜ) :
    rk ((prism hx hp k l).cut s -
        bandRes C X Y (port p k l) ≫
          (prism hy (c.toShrink.shortAt hp) k l).cut s ≫
          bandLift hx hy (port p k l))
      ≤ rk ((prism hx hp k l).cut b) := by
  let P := prism hx hp k l
  have h : bandRes C X Y (port p k l) ≫ hx.bandUnclip hy hp k l c = P.cut bᶜ := by
    rw [(c.toShrink.restrict.tight hx hy _).bandRes_eq]
    exact hx.trim_bandUnclip hy hp k l c
  suffices ∀ f : X.bandObj C (port p k l) ⟶ _,
      f ≫ bandRes C X Y (port p k l) = 0 → rk f ≤ rk (P.cut b) by
    apply this
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc,c.toShrink.bandLift_res,
      Category.comp_id, map_prism c.toShrink.restrict hx hy hp (c.toShrink.shortAt hp)
        k l hs,sub_self]
  intro f e
  have eq : f ≫ P.cut bᶜ = 0 := by rw [← h,← Category.assoc,e]; simp
  rw [P.compl hb,P.univ,Preadditive.comp_sub,Category.comp_id,sub_eq_zero] at eq
  rw [eq]
  exact rk_comp_le_right ..


lemma splinters {X : Ribbon} {p : Nat.Primes}
    (hx : X.Valid C) (hp : X.ShortAt p) (k l : ℝ)
    {B M : ℝ} (b : ∀ i ∈ X.leaves, X.flare C k l i ≤ B)
    (m : ∀ i ∈ X.leaves, ∀ g t, X.star.spoke i g t ≤ M)
    {d : ℝ} (hd : 0 < d) (z) :
    rk ((prism hx hp k l).cut (⋃ j, X.splinter d z j)) ≤
      X.leaves.card * 8 * (B * M) * d := by
  refine ((prism hx hp k l).rk_iUnion (X.splinter_sector d z)).trans
    ((Finset.sum_le_sum (fun j _ => hx.bandPrism_slab hp k l
      (X.mem_leaves.mp j.1.property).1 X.star.root_mem (X.mem_leaves.mp j.1.property).2
      b m _ (show 0 ≤ 2*d by positivity))).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

variable {I : Type} {u : I → ℝ} {X : I → Ribbon}
variable {p : I → Nat.Primes} {k l : I → ℝ} {w : I → ℝ → Set ℝ}
variable (hx : Skinny C u X) (hp : ∀ i, (X i).ShortAt (p i))

lemma approx
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (hw : ∀ i j, (w i j).OrdConnected) :
    ∃ f, SubQ u f ∧ ∀ i,
      rk ((prism (hx.valid i) (hp i) (k i) (l i)).cut ((X i).rootBox (w i)) - f i)
        ≤ Real.exp (-8 * pace (u i)) := by
  obtain ⟨B,bB,nB,hB⟩ := hx.flares (k:=k) (l:=l) hz.k hz.l
  obtain ⟨M,bM,nM,hM⟩ := hx.heights
  let q i := ((X i).leaves.card:ℝ) * 8 * (B i * M i)
  let v i := (q i + 1) * Real.exp (8 * pace (u i))
  have bv : ExpLin u v :=
    ((((hx.leaves_card.expLin.mul (.const _ 8)).mul (bB.mul bM)).add (.const _ 1))).mul
      (((Lin.refl _).pace.const_mul 8).exp)
  have nv i : 0 < v i := by
    have := nB i; have := nM i
    unfold v q
    positivity
  let d i := (v i)⁻¹
  have pos i : 0 < d i := inv_pos.mpr (nv i)
  choose z ends using fun i j => BoxSector.nearEnds (hw i j)
  have hy := hx.notch z pos (by simpa [d])
  have c i := (X i).clip_notch (pos i) (z i)
  have r i := (c i).toShrink
  have a := actTests_pf (C := C) hz
  refine ⟨_, (a.restrict hx hy (fun i => (r i).restrict) (fun _ => rfl)).comp
    ((subQ_gap hy (fun i => (r i).shortAt (hp i)) hz hw
      (fun i j => Spoke.gapped_notch _ (pos i) (ends i j))).comp (a.lift hx hy r)), fun i => ?_⟩
  refine (error (hx.valid i) (hy.valid i) (hp i) (k i) (l i) (sector (hw i))
    (.iUnion ((X i).splinter_sector _ _)) (c i)).trans ?_
  refine (splinters _ _ _ _ (fun j _ => hB i j) (hM i) (pos i) (z i)).trans ?_
  change q i * (v i)⁻¹ ≤ _
  rw [← div_eq_mul_inv,div_le_iff₀ (nv i),mul_comm]
  rw [show v i = (q i + 1) * _ from rfl,mul_assoc,← Real.exp_add,
    neg_mul, add_neg_cancel,Real.exp_zero,mul_one]
  exact le_add_of_nonneg_right zero_le_one

lemma subQ_rootBox
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    (hw : ∀ i j, (w i j).OrdConnected) :
    SubQ u (fun i => (prism (hx.valid i) (hp i) (k i) (l i)).cut ((X i).rootBox (w i))) := by
  have b := lin_boostedScale u
  obtain ⟨f,c,r⟩ := approx ((hx.comp Prod.fst).mono b) (fun _ => hp _)
    ((hz.comp _).mono b) (fun _ => hw _)
  exact .bootstrapA _ ⟨_, c, .of_forall r⟩

lemma centered
    (hz : Zone.Small u (fun i => port (p i) (k i) (l i)))
    {s : I → Set (ℝ → ℝ)}
    (hs : ∀ i, BoxSector (X i).star.face (X i).star.root (s i)) :
    SubQ u (fun i => (prism (hx.valid i) (hp i) (k i) (l i)).cut (s i)) := by
  choose w hw e using fun i => (hs i).shape
  refine .cases (fun i => 0 ∈ w i (X i).star.root) ?_ ?_
  · refine ((subQ_rootBox hx hp hz hw).reindex Subtype.val).congr ?_
    rintro ⟨i,h⟩
    congr 1
    rw [e i]
    ext t
    constructor
    · intro r j hj
      by_cases h' : j = (X i).star.root
      · rwa [h',sub_self]
      exact r j ((X i).mem_leaves.mpr ⟨hj,h'⟩)
    · exact fun r j hj => r j ((X i).mem_leaves.mp hj).1
  · refine Affordable.zero.congr ?_
    rintro ⟨i,h⟩
    have eq : s i = ∅ := by
      rw [e i]
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ r => h (by
        simpa using r _ (X i).star.root_mem)
    rw [eq, PartialSectorProj.empty]

end Gap

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
