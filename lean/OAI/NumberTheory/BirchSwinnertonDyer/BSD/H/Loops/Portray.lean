module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Anchors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Edition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DigitPrice

/-!
# Representations of digit profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open _root_.Filter Filter Topology MeasureTheory Model Approx P2.Count

variable {p : Nat.Primes} {D E : Type}
  [AddCommGroup D] [AddCommGroup E]

def first (p : Nat.Primes) : Shell p := ⟨north,1,zero_lt_one⟩

abbrev lift (T : Tests p D ℝ) : Etch p D :=
  T.reindex (horizontal north)

/-- At a given ramp width, realization of nice tests, with cash centering. -/
structure Glaze (T : Tests p D ℝ) (m : ℝ) (X : Reel Temp (CPlus p) D) : Prop where
  ribbon : T.Ribbon m
  dim : T.Dim
  nice : (lift T).Nice (first p)
  realizes : ∃ Y, X = Reel.record 0 id * Y * coin (-T.bill/2) ∧
    Detector ((lift T).gaze default (first p)) Y

/-- A loop portrays a profile via tests if test kernels agree a.e. for
ramp width tending to zero. -/
def Portrays (x : Loop (CPlus p) D) (k : ℝ) (f : Profile p D) : Prop :=
  ∃ T : ℕ+ → Tests p D ℝ, ∃ m : ℝ,
    (∀ R, Glaze (T R) m (x.reel R)) ∧
    Tests.Stabilizes atTop T (f.tests k)

namespace Glaze

variable {T U : Tests p D ℝ} {m n : ℝ} {X Y : Reel Temp (CPlus p) D}


lemma mono (h : Glaze T m X) (le : m ≤ n) : Glaze T n X :=
  { h with ribbon := h.ribbon.mono le }

lemma pull (h : Glaze T m X) (e : E ≃+ D) :
    Glaze (T.comp e) m (Reel.pull e X) := by
  refine ⟨h.ribbon.comp _,h.dim.comp _,h.nice.comp e.toAddMonoidHom,?_⟩
  obtain ⟨A,rfl,a⟩ := h.realizes
  refine ⟨_,?_,a.comp e.toAddMonoidHom⟩
  rw [T.bill_comp_of_surj e.surjective,map_mul,map_mul,pull_coin,Reel.pull_record]
  rw [Reel.record_congr _ (fun u v => show id (e u) = id (e v) ↔ id u = id v from e.injective.eq_iff)]
  rfl

lemma prod {U : Tests p E ℝ} {Y : Reel Temp (CPlus p) E}
    (h : Glaze T m X) (k : Glaze U m Y) :
    Glaze (T.prod U) m (Reel.pull Prod.fst X * Reel.pull Prod.snd Y) := by
  have e : lift (T.prod U) =
      ((lift T).comp (.fst D E)).concat ((lift U).comp (.snd D E)) := by
    unfold lift Tests.prod Tests.concat Tests.reindex Tests.retune
    congr 1
    funext i; cases i <;> rfl
  refine ⟨h.ribbon.prod k.ribbon,h.dim.prod k.dim,?_,?_⟩
  · rw [e]
    exact (h.nice.comp (.fst D E)).concat (k.nice.comp (.snd D E))
  rw [e]
  obtain ⟨A,rfl,a⟩ := h.realizes
  obtain ⟨B,rfl,b⟩ := k.realizes
  refine ⟨_,?_,(a.comp (.fst D E)).concat (b.comp (.snd D E))⟩
  rw [Tests.bill_prod h.ribbon k.ribbon,neg_add,add_div]
  simp only [map_mul,pull_coin,Reel.pull_record,id_eq]
  rw [coin_pair,mul_mul_mul_comm (Reel.record _ _)]
  rw [show Reel.record 0 Prod.fst * Reel.record 0 Prod.snd =
      (Reel.record 0 id : Reel Temp (CPlus p) (D × E)) from funext fun _ => record_mul ..]
  rfl


variable [Finite D]

lemma price (d : Dies p D) (h : Glaze T m X) (k : Glaze U n Y) (H : ℝ) :
    Price (X * Reel.shift (fun _ => H • (east:Base)) Y)
      ((∫ q, (T.crossTests U north east H).weight q ∂(Collar.unit p).shell north)
        - (T.bill + U.bill)/2) := by
  obtain ⟨A,rfl,a⟩ := h.realizes
  obtain ⟨B,rfl,b⟩ := k.realizes
  rw [sub_eq_add_neg,← neg_div,neg_add,add_div]
  apply Price.coin_pair
  intro _ l
  have pr := a.pair l 0 h.nice b k.nice d (H • (east:Base))
  dsimp only at pr
  rw [Zoom.play_zero,Reel.pull_id,
    show pitch (H • (east:Base)) = fun q => H * horizontal east q by ext; simp] at pr
  exact pr

end Glaze

namespace Portrays
variable {x y : Loop (CPlus p) D} {k : ℝ} {f g : Profile p D}

lemma earn [Finite D] (d : Dies p D) (pos : 0 < k)
    (hx : Portrays x k f) (hy : Portrays y k g) :
    x.Earn y (k * f.energy g k) := by
  obtain ⟨T,_,h,a⟩ := hx
  obtain ⟨U,_,l,b⟩ := hy
  refine ⟨_, (Tests.energy_limit d
    (Eventually.of_forall fun R => (h R).ribbon)
    (Eventually.of_forall fun R => (l R).ribbon) a b pos).const_mul _, ?_⟩
  exact fun R => ⟨_, fun H _ => Glaze.price d (h R) (l R) H,
    Tests.expands d (h R).ribbon (l R).ribbon (h R).dim (l R).dim north_east pos⟩


lemma tied [Finite D] (d : Dies p D) (pos : 0 < k)
    (hx : Portrays x k f) (hy : Portrays y k g)
    (e : ∀ r ∈ belt p, f.ker k r = g.ker k r) : x.Earn y 0 := by
  have s := earn d pos hx hy
  rwa [Profile.energy,Tests.energy_eq_zero (f.tests k) (g.tests k) e,mul_zero] at s

lemma pull (h : Portrays x k f) (e : E ≃+ D) :
    Portrays (x.pull e.toEquiv) k (f.comp e) := by
  obtain ⟨T,_,h,a⟩ := h
  refine ⟨_,_,fun R => (h R).pull e,?_⟩
  filter_upwards [a] with r hr
  filter_upwards [hr] with R hr
  rw [Tests.kernel_comp,hr]
  exact (Profile.ker_comp ..).symm

lemma tensor {z : Loop (CPlus p) E} {g : Profile p E}
    (hx : Portrays x k f) (hz : Portrays z k g) :
    Portrays (x.tensor z) k (f.prod g) := by
  obtain ⟨T,m,h,a⟩ := hx
  obtain ⟨U,n,l,b⟩ := hz
  refine ⟨_,max m n,fun R =>
    ((h R).mono (le_max_left ..)).prod ((l R).mono (le_max_right ..)),?_⟩
  filter_upwards [a,b] with r hf hg
  filter_upwards [hf,hg] with R ha hb
  change _ = (f.prod g).ker k r
  rw [Tests.prod,Tests.kernel_concat,Tests.kernel_comp,Tests.kernel_comp,ha,hb,
    Profile.prod,Profile.ker_concat,Profile.ker_comp,Profile.ker_comp]
  rfl


lemma pole [Finite D] (d : Dies p D) (hk : 0 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    Portrays (Loops.pole (k*t)) k (Profile.full p D t) := by
  let b := k*t
  have hb : 0 ≤ b := mul_nonneg hk ht
  have e :
      lift (Tests.full p D (fun r => b*r)) = Tests.full p D (pitch (b • (north:Base))) := by
    rw [Tests.full_of_dies d,Tests.full_of_dies d,
      show pitch (b • (north:Base)) = fun q => b * horizontal north q by ext; simp]
    rfl
  refine ⟨fun _ => .full p D (fun r => b*r),b,fun R =>
      ⟨⟨hb,?_,?_⟩,?_,?_,?_⟩,?_⟩
  · intro i; rw [Tests.threshold_full]; fun_prop
  · intro i r _; rw [Tests.threshold_full]
  · intro i r h; rw [Tests.threshold_full]; exact mul_nonpos_of_nonneg_of_nonpos hb h
  · rw [e]; exact .full_pitch _
  · rw [Tests.bill_full d hb (fun _ _ => rfl),e]
    exact ⟨_,rfl,Detector.full d ..⟩
  · filter_upwards [belt_ae p] with r hr
    refine Eventually.of_forall fun _ => ?_
    change _ = (Profile.full p D t).ker k r
    rw [Tests.kernel_full d,Profile.ker_full d hr,mul_right_comm k r t]

lemma act [Finite D] (d : Dies p D) (pos : 0 < k) (h : Portrays x k f) : x.Act := by
  have z := pole d pos.le (t := 0) le_rfl
  rw [mul_zero,pole_zero] at z
  exact ⟨tied d pos h h (fun _ _ => rfl), ⟨_,earn d pos h z⟩, ⟨_,earn d pos z h⟩⟩


private lemma bits_sub (p : Nat.Primes) (a b : D →+ E) :
    Bits.map p (a-b) = Bits.map p a - Bits.map p b := by
  unfold Bits.map
  have e : (a-b).toIntLinearMap = a.toIntLinearMap - b.toIntLinearMap := rfl
  rw [e]
  exact LinearMap.baseChange_sub (A := Ink p) a.toIntLinearMap b.toIntLinearMap

lemma link [Finite D] [Finite E] {z : Loop (CPlus p) E} {g : Profile p E}
    (d : Dies p D) (e : Dies p E) (pos : 0 < k)
    (hx : Portrays x k f) (hz : Portrays z k g) (u : D →+ E)
    (h : ∀ r ∈ belt p, f.ker k r ≤ (g.ker k r).comap (Bits.map p u)) :
    Link x z u := by
  let s : D × E ≃+ D × E := {
    toEquiv := peel u
    map_add' := by intros; simp [peel]; abel }
  have a := tensor hx hz
  apply tied (d.prod e) pos a (a.pull s)
  intro r hr
  let X := AddMonoidHom.fst D E
  let Y := AddMonoidHom.snd D E
  have hx : X.comp s = X := rfl
  have hy : Y.comp s = Y - u.comp X := by ext v; simp [s,peel,X,Y,sub_eq_add_neg]
  have hy' : Bits.map p (Y - u.comp X) = Bits.map p Y - Bits.map p (u.comp X) :=
    bits_sub ..
  rw [Profile.ker_comp,Profile.prod,Profile.ker_concat,Profile.ker_comp,Profile.ker_comp]
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_comap]
  rw [← LinearMap.comp_apply (Bits.map p X),← Bits.map_comp,hx,
    ← LinearMap.comp_apply (Bits.map p Y),← Bits.map_comp,hy,hy',Bits.map_comp,
    LinearMap.sub_apply,LinearMap.comp_apply]
  exact and_congr_right fun a => (Submodule.sub_mem_iff_left _ (Submodule.mem_comap.mp (h r hr a))).symm

end Portrays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
