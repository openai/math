module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Literal
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Kernel
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.API
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Literal

namespace OAI.NumberTheory.BSD.RADCOM.LitKernel.Detect

open CategoryTheory C14.Detect Step Curve Curve.Kernel LitMult AG AG.Space AG.Kernel Filter

variable {E : Curve} {s : Finset ℕ} {J : Type}

noncomputable section

/-! ## Perturbation in probe direction -/

private def start (E : Curve) :
    (Color.E.curve E).X KB ⟶ E.powX KB (fun _ : Unit => .E) :=
  Hom.pi fun _ => 𝟙 _

private def probe (E : Curve) (c : QCol ℕ) : (Color.E.curve E).X KB ⟶ E.powX KB color :=
  start E ≫ E.lin kbI color (fun _ => .E) c

private theorem probe_additive (E : Curve) (c : QCol ℕ) : (probe E c).Additive :=
  .comp (.pi fun _ => .id) (lin_additive ..)

variable {f g : Step E} {c : QCol ℕ} {D : ℕ}

private abbrev Assoc (f : Step E) (D : ℕ) : Prop :=
  Associated (f.m D) (param E .E f.v f.g.val ^ k f.r D)

private theorem probe_held (hf : f.Valid s) (ha : Assoc f D)
    (hc : Probe c) (hz : f.v * c = 0) :
    Held (probe E c) (f.m D) := by
  have h : probe E c ≫ E.row kbI .E color f.v = 0 := by
    rw [probe, Category.assoc, ← E.row_mul kbI hf.integral hc, hz, row_zero, Hom.comp_zero]
  rw [Assoc,param_eq] at ha
  exact .of_associated ha (.pow (.comap (row_additive ..) h (zAt_mem ..)) _)

private theorem probe_moved (hf : f.Valid s) (ha : Assoc f D)
    (hc : Probe c) (hz : f.v * c ≠ 0) :
    Moved (probe E c) (f.m D) := by
  obtain ⟨n,hn⟩ := mem_qInt.mp ((hf.integral.mul hc).mem () ())
  have he : f.v * c = QMat.scalar n := QMat.ext fun i j => by
    rw [QMat.scalar_apply]
    exact hn.symm
  have hn' : n ≠ 0 := fun h => hz (by simpa [h] using he)
  have hu : IsUnit (n : KB) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn')
  have h : probe E c ≫ E.row kbI .E color f.v = n • 𝟙 _ := by
    rw [probe, Category.assoc, ← E.row_mul kbI hf.integral hc, he, row_scalar,
      scalar_intCast, colorId_self, Hom.comp_zsmul, Category.comp_id, Hom.comp_zsmul]
    rfl
  rw [Assoc,param_eq] at ha
  exact .of_associated ha (.pow (.zAt (row_additive ..) h hu _) _)

/-! ## Matched targets -/

section

variable {a : Color} {u v : QRow ℕ} {P Q : (a.curve E).Point KB} {R} {x : E.world R}

private theorem sends_zero : Sends (a := a) 0 0 x := by
  rw [Sends,row_zero,Hom.zero_apply,Point.toProj_zero,Proj.map_zero]

private theorem sends_add (hv : v.Integral True (fun _ => a) color)
    (hu : Sends u P x) (h : Sends v Q x) :
    Sends (u+v) (P+Q) x := by
  rw [Sends] at *
  rw [E.row_add kbI hv, Hom.add_apply, hu, h, Point.toProj_add, Proj.map_add]

private theorem sends_zsmul (hv : v.Integral True (fun _ => a) color)
    (h : Sends v Q x) (n : ℤ) :
    Sends (n • v) (n • Q) x := by
  rw [Sends] at *
  rw [E.row_zsmul kbI hv, Hom.zsmul_apply, h, Point.toProj_zsmul, Proj.map_zsmul]

end

private abbrev Hits (f : Step E) {R} (x : E.world R) : Prop :=
  Sends (a := .E) f.v f.g.val x

variable [Fintype J] {h : J → Step E}

private theorem match_hit (hh : ∀ j, (h j).Valid s) (hit : f.Hit h)
    {R} (x : E.world R) (hx : ∀ j, Hits (h j) x) : Hits f x := by
  obtain ⟨a,hv,hg⟩ := hit.comb
  suffices ∀ t, Sends (a := .E) (∑ j ∈ t, a j • (h j).v)
      (∑ j ∈ t, a j • (h j).g).val x by
    simpa only [Hits,hv,hg] using this Finset.univ
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact sends_zero
  | @insert j t hj ih =>
      rw [Finset.sum_insert hj, add_comm, Finset.sum_insert hj, add_comm (_ • _)]
      exact sends_add ((hh j).integral.zsmul _) ih
        (sends_zsmul (hh j).integral (hx j) (a j))

private theorem match_many (hg : g.Valid s) (hh : ∀ j, (h j).Valid s)
    (hit : f.ManyHit g h) (j : J) {R} (x : E.world R)
    (hx : Hits g x) (hy : Hits (h j) x) : Hits f x := by
  obtain ⟨a,b,hv,hg'⟩ := hit.comb j
  rw [Hits, ← hv, ← hg']
  exact sends_add ((hh j).integral.zsmul _) (sends_zsmul hg.integral hx a)
    (sends_zsmul (hh j).integral hy b)

/-! ## ManyHit vanishing -/

private theorem eval_dvd {A : Type} [CommRing A] {X : Space A}
    {L M N : Line X} {u v w : X.Fn}
    (hu : u ∈ L.sects) (hv : v ∈ M.sects) (hw : w ∈ N.sects)
    (hz : ∀ ⦃S⦄ (x : X S), u x = 0 → v x = 0 → w x = 0)
    {R} {x : X R} (hx : u x = 0) :
    v x ∣ w x := by
  have h := eval_mem_span (s := Set.univ) (L := pair L M) (u := pair u v)
    (by rintro (_|_) _; exact hu; exact hv) hw
    (fun _ y h => hz y (h false trivial) (h true trivial)) x
  rw [← Ideal.mem_span_singleton]
  refine Ideal.span_le.mpr ?_ h
  rintro _ ⟨(_|_),_,rfl⟩
  · change u x ∈ Ideal.span {v x}
    rw [hx]
    exact zero_mem _
  · exact Ideal.subset_span (Set.mem_singleton _)

private abbrev p (f : Step E) := param E .E f.v f.g.val

private theorem p_mem (f : Step E) :
    p f ∈ (((Color.E.curve E).thetaAt f.g.val.toProj).pull
      (E.row kbI .E color f.v)).sects := by
  rw [p,param_eq]
  exact Line.comap_mem _ _ (zAt_mem ..)

private theorem p_zero {f : Step E} {R} {x : E.world R} :
    Hits f x ↔ p f x = 0 := sends_iff ..

private theorem many_zero (hg : g.Valid s) (hh : ∀ j, (h j).Valid s)
    (hit : f.ManyHit g h)
    (haf : Assoc f D) (hag : Assoc g D) (hah : ∀ j, Assoc (h j) D)
    (hk : ∑ j, (k g.r D + k (h j).r D) ≤ k f.r D)
    {R} (x : E.world R)
    (hx : g.m D x = 0) (hy : (∏ j, (h j).m D) x = 0) :
    f.m D x = 0 := by
  apply zero_pow_dvd haf.symm.dvd
  apply pow_eq_zero_of_le hk
  rw [← Finset.prod_pow_eq_pow_sum]
  rw [Fn.prod_apply] at hy
  rw [← zero_dvd_iff, ← hy]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ?_
  refine dvd_trans (map_dvd (Fn.eval x) (hah j).dvd) ?_
  refine eval_dvd
    (Line.pow_mem (p_mem g) (k g.r D)) (Line.pow_mem (p_mem (h j)) (k (h j).r D))
    (Line.pow_mem (p_mem f) (k g.r D + k (h j).r D))
    ?_ (nil_of_wall hag hx)
  intro S y hu hv
  rw [Fn.pow_apply] at hu hv ⊢
  exact thick_two (p_mem g) (p_mem (h j)) (p_mem f)
    (fun _ z h1 h2 => p_zero.mp (match_many hg hh hit j z (p_zero.mpr h1) (p_zero.mpr h2)))
    le_rfl hu hv

/-! ## Cutting -/

private theorem cuts_independent (hh : ∀ j, (h j).Valid s)
    (hi : Step.Independent h) (hah : ∀ j, Assoc (h j) D) :
    Cuts (fun j => (h j).m D) Finset.univ := by
  intro j _ t _ hjt _ _
  obtain ⟨c,hc,hne,hz⟩ := hi j
  refine CanCut.direction (probe_additive E c)
    (probe_moved (hh j) (hah j) hc hne) (fun i hit => ?_)
  exact probe_held (hh i) (hah i) hc (hz i (by rintro rfl; contradiction))

private theorem cuts_transverse (hg : g.Valid s) (hh : ∀ j, (h j).Valid s)
    (hi : g.Transverse h) (hag : Assoc g D) (hah : ∀ j, Assoc (h j) D) :
    Two (g.m D) (∏ j, (h j).m D) := by
  obtain ⟨⟨c,hc,hne⟩,d,hd,hz,hne'⟩ := hi
  exact .direction (probe_additive E c) (probe_moved hg hag hc hne)
    (probe_additive E d) (.prod fun j _ => probe_moved (hh j) (hah j) hd (hne' j))
    (probe_held hg hag hd hz)

/-! ## Service -/

section
variable [Arithmetic]

private theorem assoc (hf : f.Valid s) : ∀ᶠ D in divFilter, Assoc f D :=
  wall_associated E hf.integral (E.dyadic_le_tors f.g.property) hf.pos.le

private theorem mult (hf : f.Valid s) : Mult s f.dec f.m :=
  .wall hf.integral hf.cols (E.dyadic_le_tors f.g.property) hf.pos.le

end

public theorem kernel [Arithmetic] [CubeLaw] [RR] [DivLES] :
    C14.Detect.Kernel where
  rectangle := by
    intro E J _ _ f h s A _ hf hh hi hit w pd
    apply img_cuts w (mult hf) (fun j => mult (hh j)) pd
    filter_upwards [assoc hf, eventually_all.mpr (fun j => assoc (hh j)),
      eventually_thick (fun j => (hh j).pos.le) hit.thick] with D haf hah hk
    exact ⟨cuts_independent hh hi hah,
      fun _ x => rect haf hah hk (fun _ => match_hit hh hit) x⟩
  product := by
    intro E J _ _ f g h s A _ hf hg hh hi hit w pd
    apply img_two w (mult hf) (mult hg) (.prod fun j => mult (hh j)) pd
    filter_upwards [assoc hf, assoc hg, eventually_all.mpr (fun j => assoc (hh j)),
      eventually_thick (fun j => add_nonneg hg.pos.le (hh j).pos.le) hit.thick,
      eventually_all.mpr (fun j => eventually_k_add hg.pos.le (hh j).pos.le)]
      with D haf hag hah hk hk'
    simp_rw [hk'] at hk
    rw [Finset.prod_apply]
    exact ⟨cuts_transverse hg hh hi hag hah,
      fun _ => many_zero hg hh hit haf hag hah hk⟩

end
end OAI.NumberTheory.BSD.RADCOM.LitKernel.Detect
