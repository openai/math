module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.UL
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Basic
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap

/-!
# Rank ultraproduct convergence of Euler polynomials and Grams

We express convergence via Pen isomorphism on a nonempty grid. For actual
interpolation we need more than the grid: we extend to its upper hull.
This works in every test extension too.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Filter Topology Eul

set_option maxHeartbeats 60000

variable {ι : Type*} {U : Ultrafilter ι} {T : Tower}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {F G H : ∀ i, Pen T (C i)} {D E : Set (HMat ℕ)} {S R : Finset ℕ}

lemma ULFits.hull [T.Laws] (h : ULFits U F D)
    (hc : Cofinal S D)
    (hf : ∀ᶠ i in (U : Filter ι), (F i).Ex)
    (hs : ∀ᶠ i in (U : Filter ι), (F i).supp = S) :
    ULFits U F (hull S D) := by
  have hm {u} (hu : u ∈ Pen.hull S D) : ∀ᶠ i in (U : Filter ι), u ∈ (F i).dom := by
    obtain ⟨hwidth, v, hv, hle⟩ := hu
    filter_upwards [hf, hs, h.mem hv] with i hi hs hv
    exact hi.upper hv (hs.symm ▸ hwidth) hle
  refine ⟨fun hu => hm hu, ?_⟩
  intro u hu
  obtain ⟨v, hv, _, hle⟩ := hc u hu.1
  apply (h.obj hv).of_le
  filter_upwards [hf, hm hu, h.mem hv] with i hi hu hv
  exact hi.rk_mono hu hv hle

lemma ULFits.boxDom [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
    [∀ i, (C i).ProductLength] (hf : ULFits U F D) (hg : ULFits U G E)
    (hj : ∀ᶠ i in (U : Filter ι), (H i).Joint (F i) (G i)) :
    ULFits U H (boxDom D E) where
  mem := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    filter_upwards [hf.mem hu, hg.mem hv, hj] with i hu hv hj using hj.mem hu hv
  obj := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    apply ((hf.obj hu).mul (hg.obj hv)).congr
    filter_upwards [hf.mem hu, hg.mem hv, hj] with i hu hv hj using (hj.obj hu hv).symm

variable [Small.{1} ι] [UPTheory]
variable {F' G' H' : Pen T (UP U C)}

/-- Convergence via identification with the rank ultraproduct, up to
iso on a nonempty grid. -/
structure Conv (U : Ultrafilter ι) (F : ∀ i, Pen T (C i)) (F' : Pen T (UP U C)) : Prop where
  supp : ∀ᶠ i in (U : Filter ι), (F i).supp = F'.supp
  grid : ∃ D, Grid F'.supp D ∧ D.Nonempty ∧ D ⊆ F'.dom ∧ ULFits U F D ∧
    ∃ a, (ul U F F'.supp D).IsoOn F' a D

lemma Conv.tendsto_ep [T.Laws] [Laws] (h : Conv U F F')
    (hf : ∀ᶠ i in (U : Filter ι), (F i).Ex) (hf' : F'.Ex)
    (A : DiffOp (HMat ℕ)) {w : ι → HMat ℕ} {W} (hw : Tendsto w U (𝓝 W)) :
    Tendsto (fun i => (A • (F i).ep Ob.rk) (w i)) U (𝓝 ((A • F'.ep Ob.rk) W)) := by
  obtain ⟨D, hd, hn, hs, fit, a, iso⟩ := h.grid
  have fit' := fit.hull (hd.cofinal hn) hf h.supp
  have ulEx := fit'.ex hd.hull hf
  have hiso : (ul U F F'.supp (hull F'.supp D)).IsoOn F' a D :=
    iso.of_eqOn ⟨fun _ => rfl, fun _ _ _ => rfl⟩ (.refl ..)
  have hi := (hiso.extend ulEx.toLex hf'.toLex (Set.subset_inter hd.subset_hull hs)
    (hd.cofinal hn)).1.left (hf'.hull_subset hs)
  apply (hd.hull.cone (hn.mono hd.subset_hull)).tendsto_op hf'.shell_rank _ _ A hw
  · filter_upwards [hf, h.supp] with i hf hsi
    rw [← hsi]
    exact hf.shell_rank
  · intro u hu
    have hu' := hf'.hull_subset hs hu
    have he := additiveOn_rank.iso_eq (hi.on hu) (hi.isIso hu) trivial trivial
    rw [hf'.ep_rank hu', ← he]
    apply (fit'.tendsto_rk hu).congr'
    filter_upwards [hf, fit'.mem hu] with i hf hu using (hf.ep_rank hu).symm

lemma Conv.const {C : Sheet} [C.Length] {F : Pen T C} (hd : Grid F.supp F.dom)
    (hn : F.dom.Nonempty) (U : Ultrafilter ι) :
    Conv U (fun _ => F) (F.push (UP.diag U C)) where
  supp := .of_forall fun _ => rfl
  grid := by
    refine ⟨F.dom, hd, hn, subset_rfl, ⟨fun hu => .of_forall fun _ => hu,
      fun _ => .const ..⟩, _, IsoOn.refl _ _⟩

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (C i).Reg]

lemma ULFits.joint (hf : ULFits U F D) (hg : ULFits U G E) (hs : Disjoint S R)
    (hj : ∀ᶠ i in (U : Filter ι), (H i).Joint (F i) (G i)) :
    (ul U H (S ∪ R) (Pen.boxDom D E)).Joint (ul U F S D) (ul U G R E) where
  supp := rfl
  disjoint := hs
  mem hu hv := mem_boxDom hu hv
  obj hu hv := by
    simp only [ul_obj]
    rw [← UP.ob_mul (hf.obj hu) (hg.obj hv)]
    apply UP.ob_congr
    filter_upwards [hf.mem hu, hg.mem hv, hj] with i hu hv hj using hj.obj hu hv
  map hu hu' hv hv' hs ht := by
    simp only [ul_map]
    rw [← UP.arr_mul (hf.map hu hu' _) (hg.map hv hv' _)]
    apply UP.arr_congr
    filter_upwards [hf.mem hu, hf.mem hu', hg.mem hv, hg.mem hv', hj]
      with i hu hu' hv hv' hj using hj.map hu hu' hv hv' hs ht

lemma Conv.joint [T.BasicLaws] (hf : Conv U F F') (hg : Conv U G G')
    (hj : ∀ᶠ i in (U : Filter ι), (H i).Joint (F i) (G i))
    (hj' : H'.Joint F' G')
    (ha : ∀ᶠ i in (U : Filter ι), (H i).Act) (ha' : H'.Act) :
    Conv U H H' where
  supp := by
    filter_upwards [hf.supp, hg.supp, hj] with i hf hg hj
    rw [hj.supp, hj'.supp, hf, hg]
  grid := by
    obtain ⟨D, hd, nd, sd, fd, a, ia⟩ := hf.grid
    obtain ⟨E, he, ne, se, fe, b, ib⟩ := hg.grid
    have hs : boxDom D E ⊆ H'.dom := (boxDom_mono sd se).trans hj'.subset
    have grid := hd.boxDom he hj'.disjoint
    have fit := fd.boxDom fe hj
    rw [hj'.supp]
    refine ⟨boxDom D E, grid, ⟨_, mem_boxDom nd.some_mem ne.some_mem⟩, hs, fit, ?_⟩
    have iso := (fd.joint fe hj'.disjoint hj).mulIsoBox hj'
      (ia.iso Set.inter_subset_left) (ib.iso Set.inter_subset_left)
    rw [ul_dom, ul_dom, Set.inter_eq_left.mpr sd, Set.inter_eq_left.mpr se] at iso
    exact ⟨_, iso.uncurryBox hd.toWidths he.toWidths hj'.disjoint
      (fit.act grid.toWidths ha) ha' (Set.subset_inter subset_rfl hs)⟩

variable [∀ i, (C i).Linear KB] [∀ i, (C i).Compatible KB] [T.Laws] [Laws]

lemma Conv.prod (hf : Conv U F F') (hg : Conv U G G')
    (hr : ∀ᶠ i in (U : Filter ι), (F i).Ready (G i)) (hr' : F'.Ready G') :
    Conv U (fun i => (F i).prod (G i)) (F'.prod G') :=
  hf.joint hg (hr.mono fun _ h => h.product.toJoint) hr'.product.toJoint
    (hr.mono fun _ h => h.lex.toAct) hr'.lex.toAct

lemma Conv.tendsto_gram [∀ i, (C i).Biexact] (h : Conv U F F')
    (hf : ∀ᶠ i in (U : Filter ι), (F i).Fine) (hf' : F'.Fine)
    {Y : ∀ i, Tests T (C i)} {Y' : Tests T (UP U C)}
    (hy : ∀ᶠ i in (U : Filter ι), (Y i).Valid) (hy' : Y'.Valid)
    (hc : ∀ S, Batch S → Conv U (fun i => Y i S) (Y' S))
    {w : ι → HMat ℕ} {W} (hw : Tendsto w U (𝓝 W)) :
    Tendsto (fun i => (F i).gram (Y i) Ob.rk (w i)) U (𝓝 (F'.gram Y' Ob.rk W)) := by
  unfold gram
  suffices ∀ S, Fresh F'.supp S → ∀ A : DiffOp (HMat ℕ),
      Tendsto (fun i => (A • (F i).extSys (Y i) Ob.rk S) (w i)) U
        (𝓝 ((A • F'.extSys Y' Ob.rk S) W)) from
    (Eul.tendsto_gram this).congr' (h.supp.mono fun _ hs => by rw [← hs])
  intro S hs A
  have hr' := Ready.of_biexact (by rw [hy'.supp hs.batch]; exact hs.disjoint)
    hf'.lex (hy'.fine hs.batch).lex hf'.linear (hy'.fine hs.batch).linear
  have hr : ∀ᶠ i in (U : Filter ι), (F i).Ready (Y i S) := by
    filter_upwards [hf, hy, h.supp] with i hf hy hsi
    exact Ready.of_biexact (by rw [hy.supp hs.batch, hsi]; exact hs.disjoint)
      hf.lex (hy.fine hs.batch).lex hf.linear (hy.fine hs.batch).linear
  exact (h.prod (hc S hs.batch) hr hr').tendsto_ep (by
    filter_upwards [hr, hf, hy] with i hr hf hy using hr.ex hf.ex (hy.fine hs.batch).ex)
    (hr'.ex hf'.ex (hy'.fine hs.batch).ex) A hw

end OAI.NumberTheory.BSD.RADCOM.Pen
