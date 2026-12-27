module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Access
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Kite

/-!
# Level change

The morphism `down` reducing level. Fiber enumeration on
the uniformizing charts. Also the facts that both `down` and
the fiberwise multiplication `times` (positive multiplier)
are proper and locally diffeomorphic on complex points.
Finite étale in a later file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter _root_.Topology Topology
open BSD.Common BSD.Plate
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Garden

open Edge Polar

instance {p} (s : Spray.Stair p) (j) : Tall (s.D j) := ⟨s.large j⟩

variable {D L t : ℕ} [Tall D] [Tall L] (d : D ∣ L) (r : ℚ →+* ℂ)

lemma exists_down (d : D ∣ L) (t : ℕ) :
    ∃ f : vine L t ⟶ vine D t, ∀ r M (z : ℂ), 0 < z.im → ∀ x,
      f.hom.app r (ch r M z x) = ch r (redLabel d M) z x := by
  unfold ch vine; rw [seed_eq D,seed_eq L]; exact Y.Wave.level (Y.Wave.keeps_reduction d) t

def down (d : D ∣ L) (t : ℕ) : vine L t ⟶ vine D t :=
  (exists_down d t).choose

lemma down_ch (M) {z : ℂ} (hz : 0 < z.im) (x) :
    (down d t).hom.app r (ch r M z x) = ch r (redLabel d M) z x :=
  (exists_down d t).choose_spec r M z hz x

lemma down_book (M) {q : Plane t} (hq : 0 < q.1.im) :
    (down d t).hom.app r ((book L t r).ch M q) =
      (book D t r).ch (redLabel d M) q := by
  rw [book_ch,book_ch,down_ch d r M hq]

lemma down_rootPt (M) {z : ℂ} (hz : 0 < z.im) :
    (down d 0).hom.app r (rootPt r M z) = rootPt r (redLabel d M) z :=
  down_ch d r M hz 0

lemma down_self (D t : ℕ) [Tall D] : down (dvd_refl D) t = 𝟙 _ :=
  ext_ch (algebraMap ℚ ℂ) fun M z hz x => by rw [down_ch _ _ _ hz, redLabel_self]; rfl

lemma down_comp {K} [Tall K] (e : L ∣ K) (t) :
    down e t ≫ down d t = down (d.trans e) t :=
  ext_ch (algebraMap ℚ ℂ) fun M z hz x => by
    rw [QP.comp_hom, Sch.comp_app, down_ch _ _ _ hz, down_ch _ _ _ hz, down_ch _ _ _ hz,
      redLabel_redLabel]

lemma down_foot (t) :
    down d t ≫ foot D t = foot L t ≫ down d 0 :=
  ext_ch (algebraMap ℚ ℂ) fun M z hz x => by
    rw [QP.comp_hom,QP.comp_hom,Sch.comp_app,Sch.comp_app,
      down_ch _ _ _ hz,foot_ch _ _ hz,foot_ch _ _ hz,down_rootPt _ _ _ hz]

/-- Fiber-preserving determination of marking and torus coordinates. -/
lemma down_inj {M N : Label L} (hn : redLabel d M = redLabel d N) {z : ℂ} (hz : 0 < z.im)
    {x y : Fin t → Tor} (e : ch r M z x = ch r N z y) : M = N ∧ x = y := by
  have h := congrArg ((foot L t).hom.app r) e
  rw [foot_ch _ _ hz,foot_ch _ _ hz] at h
  obtain ⟨γ,rfl,hγ⟩ := rootPt_trans r hz hz h
  rw [redLabel_tag] at hn
  obtain rfl := Sector.free (Tall.min D) hz hγ hn.symm
  rw [tag_one] at *
  exact ⟨rfl,inj_ch r M hz e⟩

lemma down_root_inj {M N : Label L} (hn : redLabel d M = redLabel d N)
    {z : ℂ} (hz : 0 < z.im) (e : rootPt r M z = rootPt r N z) : M = N :=
  (down_inj d r hn hz e).1

lemma down_root_fiber (M) {z : ℂ} (hz : 0 < z.im) (q) :
    (down d 0).hom.app r q = rootPt r M z ↔
      ∃ N, redLabel d N = M ∧ rootPt r N z = q := by
  refine ⟨?_,by rintro ⟨N,rfl,rfl⟩; exact down_rootPt _ _ _ hz⟩
  obtain ⟨P,w,hw,rfl⟩ := onto_rootPt r q
  rw [down_rootPt _ _ _ hw]
  intro e
  obtain ⟨γ,rfl,rfl⟩ := rootPt_trans r hw hz e
  exact ⟨_, redLabel_tag d γ P, rootPt_switch _ _ _ hw⟩

lemma down_fiber (M) {z : ℂ} (hz : 0 < z.im) (x) (q) :
    (down d t).hom.app r q = ch r M z x ↔
      ∃ N, redLabel d N = M ∧ ch r N z x = q := by
  refine ⟨?_,by rintro ⟨N,rfl,rfl⟩; exact down_ch _ _ _ hz _⟩
  intro h
  obtain ⟨N,rfl,e⟩ := (down_root_fiber d r M hz ((foot L t).hom.app r q)).mp (by
    change (foot L t ≫ down d 0).hom.app r q = _
    rw [← down_foot, QP.comp_hom,Sch.comp_app,h,foot_ch _ _ hz])
  obtain ⟨y,rfl⟩ := (fiber_ch r N hz _).mp e.symm
  rw [down_ch _ _ _ hz] at h
  obtain rfl := inj_ch _ _ hz h
  exact ⟨N,rfl,rfl⟩

lemma down_surjective (t) : Function.Surjective ((down d t).hom.app r) := by
  intro p
  obtain ⟨M,z,x,hz,rfl⟩ := onto_ch r p
  obtain ⟨N,rfl⟩ := redLabel_surjective d M
  exact ⟨_,down_ch d r N hz x⟩

lemma times_foot (D t N : ℕ) [Tall D] :
    times D t N ≫ foot D t = foot D t :=
  linear_foot ..

lemma times_book (N) (M : Label D) {q : Plane t} (hq : 0 < q.1.im) :
    (times D t N).hom.app r ((book D t r).ch M q) =
      (book D t r).ch M (q.1,N • q.2) := by
  rw [book_ch,book_ch,times_ch _ _ _ hq,map_nsmul]

private lemma locally (f : vine L t ⟶ vine D t)
    (g : Plane t ≃ₗ[ℝ] Plane t) (h : ∀ q, (g q).1 = q.1)
    (hf : ∀ M, ∃ N, ∀ q, 0 < q.1.im →
      f.hom.app r ((book L t r).ch M q) = (book D t r).ch N (g q)) (p) :
    ∃ u, ((vine L t).scene r).toStage.LocalIso ((vine D t).scene r).toStage
      (f.hom.app r) u p := by
  let a := book L t r
  let b := book D t r
  obtain ⟨M,q,hq,rfl⟩ := a.onto p
  obtain ⟨N,he⟩ := hf M
  obtain ⟨v,hv⟩ := a.local_ch M q hq
  obtain ⟨w,hw⟩ := b.local_ch N (g q) (by rwa [h])
  have hx := (Stage.LocalIso.linear g q).trans hw
  have e : v (a.ch M q) = q := hv.left.eq_of_nhds
  rw [← e] at hx
  refine ⟨_,(hv.symm.trans hx).congr ?_ (.refl ..)⟩
  filter_upwards [hv.right, hv.symm.continuousAt.eventually
    (near_high (by rwa [e]))] with y ey hpos
  exact (he _ hpos).symm.trans (congrArg (f.hom.app r) ey)

lemma local_down (p) :
    ∃ u, ((vine L t).scene r).toStage.LocalIso ((vine D t).scene r).toStage
      ((down d t).hom.app r) u p :=
  locally r _ (.refl ..) (fun _ => rfl)
    (fun M => ⟨_,fun _ hq => down_book d r M hq⟩) p

lemma local_times (N : ℕ) [NeZero N] (p) :
    ∃ u, ((vine D t).scene r).toStage.LocalIso ((vine D t).scene r).toStage
      ((times D t N).hom.app r) u p :=
  locally r _ (LinearEquiv.prodCongr (.refl ..)
    (.smulOfNeZero ℝ (Fiber t) N (NeZero.ne _))) (fun _ => rfl)
    (fun M => ⟨M,fun q hq => by
      rw [times_book _ _ _ hq,← Nat.cast_smul_eq_nsmul ℝ]
      rfl⟩) p

lemma proper_down (t) : IsProperMap ((down d t).hom.app r) := by
  have c := (down d t).hom.continuous_app r
  have := ((vine D t).scene r).t2
  have := (vine D t).space.locallyCompact_pt r
  refine isProperMap_iff_isCompact_preimage.mpr ⟨c,fun K hK => ?_⟩
  apply (book L t r).compact _ (hK.isClosed.preimage c)
  intro M
  filter_upwards [(book D t r).avoids hK (redLabel d M),
    tendsto_comap.eventually (eventually_gt_atTop 0)] with z h hz x
  rw [Set.mem_preimage, down_book _ _ _ hz]
  exact h x

lemma proper_times (D t N : ℕ) [Tall D] (r : ℚ →+* ℂ) :
    IsProperMap ((times D t N).hom.app r) := by
  have := ((vine D t).scene r).t2
  refine isProperMap_of_comp_of_t2 ((times D t N).hom.continuous_app _)
    ((foot D t).hom.continuous_app _) ?_
  change IsProperMap ((times D t N ≫ foot D t).hom.app r)
  rw [times_foot]
  exact proper_foot ..

lemma times_fiber (N : ℕ) (M : Label D) {z : ℂ} (hz : 0 < z.im) (x) (q) :
    (times D t N).hom.app r q = ch r M z x ↔
      ∃ y, N • y = x ∧ ch r M z y = q := by
  refine ⟨?_,by rintro ⟨y,rfl,rfl⟩; exact times_ch _ _ _ hz _⟩
  intro e
  obtain ⟨y,rfl⟩ := (fiber_ch _ _ hz q).mp (by
    rw [← times_foot D t N,QP.comp_hom,Sch.comp_app,e,foot_ch _ _ hz])
  rw [times_ch _ _ _ hz] at e
  exact ⟨y,inj_ch _ _ hz e,rfl⟩

lemma tor_div (N : ℕ) [NeZero N] (x : Tor) : ∃ y, N • y = x := by
  obtain ⟨x,rfl⟩ := proj_surjective x
  exact ⟨proj ((N : ℝ)⁻¹ • x), by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (NeZero.ne _)]⟩

lemma times_surjective (D t N : ℕ) [Tall D] [NeZero N] (r : ℚ →+* ℂ) :
    Function.Surjective ((times D t N).hom.app r) := by
  intro p
  obtain ⟨M,z,x,hz,rfl⟩ := onto_ch r p
  choose y hy using fun i => tor_div N (x i)
  exact ⟨_,(times_fiber _ _ _ hz x _).mpr ⟨y,funext hy,rfl⟩⟩

lemma times_down (t N) :
    times L t N ≫ down d t = down d t ≫ times D t N :=
  ext_ch (algebraMap ℚ ℂ) fun M z hz x => by
    rw [QP.comp_hom,QP.comp_hom,Sch.comp_app,Sch.comp_app,
      times_ch _ _ _ hz,down_ch _ _ _ hz,down_ch _ _ _ hz,times_ch _ _ _ hz]

lemma deck_down (g : Label L) (t) :
    deck g t ≫ down d t = down d t ≫ deck (redLabel d g) t :=
  ext_ch (algebraMap ℚ ℂ) fun M z hz x => by
    rw [QP.comp_hom,QP.comp_hom,Sch.comp_app,Sch.comp_app,
      deck_ch _ _ _ hz,down_ch _ _ _ hz,down_ch _ _ _ hz,deck_ch _ _ _ hz,map_mul]

lemma sectionOf_down {N} (e : L = D * N) (P : Fin t → Tile D) :
    sectionOf (thick e ∘ P) ≫ down d t = down d 0 ≫ sectionOf P :=
  ext_rootPt (algebraMap ℚ ℂ) fun M z hz => by
    rw [QP.comp_hom,QP.comp_hom,Sch.comp_app,Sch.comp_app,
      sectionOf_rootPt _ _ _ hz,down_ch _ _ _ hz,down_rootPt _ _ _ hz,sectionOf_rootPt _ _ _ hz]
    exact congrArg _ (funext fun i => spot_thick e M (P i))

end BSD.P6.Esis.Garden

end OAI.NumberTheory.BirchSwinnertonDyer
