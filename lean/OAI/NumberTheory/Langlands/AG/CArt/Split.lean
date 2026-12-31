module

public import OAI.NumberTheory.Langlands.AG.CArt.Pocket

/-!
# Splitting at the product stamp
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}
variable {A B C : CommAlgCat.{0} k} {φ : A ⟶ B} {ψ : B ⟶ C}
variable {x : X A} {y : X B} {z : X C}

abbrev slice (e : t.ideal ≤ s.ideal) (P : WPerf t.cut t.cutGD.steps) :=
  P.pullF (EStamp.cutSliceGD e).steps

lemma slice_supp (e : t.ideal ≤ s.ideal) {P} (p : WPerf.Supp P (t.trace u)) :
    (slice e P).Supp (s.trace u) :=
  p.pullF _ (fun x h => by
    change ptMap t.inc (ptMap (EStamp.cutSlice e) x) ∈ u at h
    rwa [←ptMap_comp] at h)

lemma slice_of (e : t.ideal ≤ s.ideal) {P} (p : WPerf.Supp P (t.trace u)) :
    WK.slice e u (WK.of _ p) = WK.of _ (slice_supp e p) :=
  WK.pullG_of ..

lemma land_to {P : CD s.cutGD.mesh} (p : P.Cart) :
    To ((resident P).pull (iMap s)) P :=
  ⟨land P, fun _ w => land_qi P p w⟩

lemma slice_to (e : t.ideal ≤ s.ideal) (P : WPerf t.cut t.cutGD.steps) :
    To (((resident P.cd)).pull (iMap s)) (slice e P).cd :=
  (land_to P.cart_cd).pull (mMap (EStamp.cutSliceGD e))

lemma slice_resident (e : t.ideal ≤ s.ideal) (P : WPerf t.cut t.cutGD.steps) :
    To ((brine s).tensor (resident P.cd)) (resident (slice e P).cd) :=
  projection (resident_cart P.cart_cd) (slice_to e P)

section

variable {L : Mesh k} {D E F : CD L}

lemma To.resolution (i : To E F) (r : CD.Resolution D F) : CD.Resolution D E :=
  let ⟨_, j⟩ := i; r.of_trans j

lemma resolution_tensor (r : CD.Resolution D E) (p : F.Perf) :
    CD.Resolution (F.tensor D) (F.tensor E) :=
  ⟨fun _ x => (p x).tensor (r.1 x), To.tensor r.2 p⟩

lemma tensor_cart (d : D.Cart) (e : E.Cart) : (D.tensor E).Cart :=
  fun _ _ _ _ _ a => (d a).tensor (e a)

lemma tensor_eqv {f : D ⟶ E} (i : CD.Eqv f) (F : CD L) :
    CD.Eqv (f.tensor (𝟙 F)) := fun _ x => (i x).tensor (isEqv_id _)

end

abbrev cord (s : EStamp G) := WPerf.line s.L

lemma layer_to (s t : EStamp G) (D : CD G.mesh) :
    To (((layer s t).single 0).tensor D) ((cord s).cd.tensor ((brine t).tensor D)) := by
  let f : (cord s).cd.tensor (brine t) ⟶ (layer s t).single 0 :=
    ⟨fun x => tensorSingle ((line s).obj x) ((salt t).obj x), fun _ => rel_ext fun _ => rfl⟩
  have i : CD.Eqv f := fun _ _ => isEqv_of_bijective bijective_id
  exact (To.of_eqv (tensor_eqv i D)).trans (CD.tensor_assoc ..)

variable (s t) (P : WPerf (s.mul t).cut (s.mul t).cutGD.steps)

abbrev base := resident P.cd
abbrev left := ((layer s t).single 0).tensor (base s t P)
abbrev middle := (brine (s.mul t)).tensor (base s t P)
abbrev right := (pocket s t).tensor (base s t P)
abbrev cutS := slice (s.mul_le_left t) P
abbrev cutT := slice (s.mul_le_right t) P

lemma layer_triangle : CD.Triangle (left s t P) (middle s t P) (right s t P) :=
  (MD.pair_triangle (layerIn s t)).tensor _

lemma left_to :
    To (left s t P) ((cord s).cd.tensor (resident (cutT s t P).cd)) :=
  (layer_to s t _).trans ((slice_resident ..).tensor (cord s).perf_cd)

lemma middle_to : To (middle s t P) (resident P.cd) :=
  projection (resident_cart P.cart_cd) (land_to P.cart_cd)

lemma right_to (sharp : s.Sharp) :
    ∃ f : right s t P ⟶ resident (cutS s t P).cd, NetQI f := by
  obtain ⟨g, i⟩ := slice_resident (s.mul_le_left t) P
  exact ⟨(spill s t).tensor (𝟙 _) ≫ g,
    fun _ x => (i x.val).comp (spill_resident s t P sharp x)⟩

lemma right_cart : (right s t P).Cart :=
  tensor_cart (pocket_cart s t) (resident_cart P.cart_cd)

variable {P s t}

lemma right_class [MeshAPI k] (h : G.CanNet) (sharp : s.Sharp)
    (w : (cutS s t P).Supp (s.trace u)) :
    ∃ R : WPerf X G.steps, ∃ r : R.Supp u, (∃ f : R.cd ⟶ right s t P, NetQI f) ∧
      WK.cPush s u (WK.of _ w) = WK.of R r := by
  obtain ⟨g, i⟩ := right_to s t P sharp
  obtain ⟨R, r, f, j⟩ := ((resident_ready sharp w).of_qi i (right_cart s t P)).resolve h
  refine ⟨R, r, ⟨f, j⟩, ?_⟩
  rw [push_of h sharp w]
  exact wt_resolution h r (f := f ≫ g) (fun _ x => (i x).comp (j x))

lemma mul_of (L : ELine G) {R : WPerf X G.steps} (r : R.Supp u) :
    WK.mul Set.inter_subset_right (WK.LE L) (WK.of _ r) =
      WK.of _ ((WPerf.supp_univ (WPerf.line L)).tensor r Set.inter_subset_right) :=
  WK.mul_of ..

lemma net_resolution_tensor {L R : WPerf X G.steps} {B D : CD G.mesh}
    (t : To B (L.cd.tensor D)) (r : CD.Resolution R.net D.net) :
    CD.Resolution (L.tensor R).net B.net :=
  (t.pull G.toMesh).resolution (resolution_tensor r L.perf_net)

lemma split_of [MeshAPI k] (h : G.CanNet) (sharp : (s.mul t).Sharp)
    (p : P.Supp ((s.mul t).trace u)) :
    WK.cPush (s.mul t) u (WK.of P p) =
      WK.cPush s u (WK.slice (s.mul_le_left t) u (WK.of P p)) +
      WK.mul Set.inter_subset_right (WK.LE s.L)
        (WK.cPush t u (WK.slice (s.mul_le_right t) u (WK.of P p))) := by
  obtain ⟨ss, tt⟩ := sharp_iff.mp sharp
  obtain ⟨R, r, ⟨f, i⟩, e⟩ := right_class h ss (slice_supp _ p)
  obtain ⟨M, m, g, j⟩ := (resident_ready sharp p).resolve h
  have w := slice_supp (s.mul_le_right t) p
  obtain ⟨L, l, a, b⟩ := (resident_ready tt w).resolve h
  rw [slice_of, e, slice_of, push_of h sharp p, push_of h tt w, wt_resolution h m j,
    wt_resolution h l b, mul_of, add_comm]
  refine WK.of_triangle _ _ _ (MeshAPI.triangle h ?_)
  exact ((layer_triangle s t P).pull G.toMesh).resolve
    (net_resolution_tensor (L := cord s) (R := L) (left_to s t P) ⟨L.perf_net, a.net, b⟩)
    (((middle_to s t P).pull G.toMesh).resolution ⟨M.perf_net, g.net, j⟩)
    ⟨R.perf_net, f.net, i⟩

end CArt
end OAI.NumberTheory.Langlands.AG
