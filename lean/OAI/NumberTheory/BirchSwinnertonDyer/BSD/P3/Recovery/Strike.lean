module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.PrefixAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cabin

/-!
# Extracting at a strike

Pass to matching spots, lift any wires (not necessarily given as maps)
to maps on the common source, and apply the pin-to-depth lemma.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Raw Stars P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

abbrev Wire {C : Context} (D : Sheet C) (M : FAb) := Pro.const.obj (D.W.obj M.obj)

variable {C : Context} {B : Block C} {D : Sheet C} {M : FAb}
    {v : Place ℚ} {F : Level} {i j : B.J}

lemma fit_map {X Y T : Book C} (f : X ⟶ Y)
    (inj : ∀ x, ap f x = 0 → x = 0)
    (g : T ⟶ Y) (l : El T → El X) (h : ∀ t, ap f (l t) = ap g t) :
    ∃ m : T ⟶ X, ∀ t, ap m t = l t := by
  have hi := (injective_iff_map_eq_zero _).mpr inj
  have : Mono f := (FM.mono_iff_injective _).mpr hi
  have p : (Subobject.mk f).Factors g := (FM.factors_iff ..).mpr fun t =>
    (FM.mem_mk ..).mpr ⟨_, h t⟩
  obtain ⟨m,rfl⟩ := (Subobject.mk_factors_iff f g).mp p
  exact ⟨m,fun t => hi ((ap_comp ..).symm.trans (h t).symm)⟩

variable {q : Cell F v}

lemma Blank.of_spot {x : Val D (B.vertex (n:=.laur v) i) M}
    (h : spot q x = 0) : Blank q x := by
  rw [Blank,h]
  exact deep_zero

lemma Blank.sub {x y : Val D (B.vertex (n:=.laur v) i) M}
    (h : Blank q x) (k : Blank q y) : Blank q (x-y) := by
  rw [Blank,map_sub]
  exact Deep.sub h k

lemma Blank.uniq {x : Val D (B.vertex (n:=.laur v) i) M} {a b : Thread D M}
    (h : Blank q (x - tap _ a)) (k : Blank q (x - tap _ b)) : a = b := by
  apply sub_eq_zero.mp
  apply blank_tap q i
  have e := k.sub h
  rwa [sub_sub_sub_cancel_left, ←map_sub] at e

variable {T : Book C}

lemma blank_map (w : Cell F v)
    (x : T ⟶ Pro.const.obj (Vert D v i M)) (deep : ∀ t, Deep (a:=B.vertex i) 0 (ap x t)) :
    ∃ b : T ⟶ Wire D M, ∀ t, Blank w (ap x t - tap (B.vertex i) (ap b t)) := by
  choose b hb using fun t => exists_blank w (deep t)
  let u := B.vertex (n:=.laur v) i
  let q := Pro.const.map (D.act u (visor w u.val.root) ≫ (D.depth u M (D.width i / F.mass w.val)).proj)
  have eq (x : Val D u M) : ap q x = 0 ↔ Blank w x := by
    rw [Blank,Deep,spot,← pap_proj_zero,← pap_comp]; rfl
  let p := Pro.const.map (D.tap u M)
  obtain ⟨b',eb⟩ := fit_map (p ≫ q) (fun z hz => blank_tap w i z
      ((eq _).mp ((ap_comp ..).symm.trans hz)))
    (x ≫ q) b (fun t => by rw [ap_comp,ap_comp,eq_comm,←sub_eq_zero,←map_sub,eq]; exact hb t)
  exact ⟨b',fun t => by rw [eb]; exact hb t⟩

private lemma turn_injective (γ : F.G) : Function.Injective (turn (v:=v) γ) :=
  Function.LeftInverse.injective (g:=turn γ⁻¹) (fun w => by rw [← turn_mul,inv_mul_cancel,turn_one])

private lemma tip_spot (ij : i ≠ j) (γ : F.G) (p : Window) (w : Cell F v)
    (y : Val D (B.vertex (n:=.laur v) j) M) :
    step (b:=B.localArc i j γ p) (tip ij) (spot (turn γ w) y) =
      spot w (step (tip ij) y) := by
  let a := B.vertex (n:=.laur v) j
  let b := B.localArc (v:=v) i j γ p
  have h := visor_label (M:=M) (turn γ w) a.val.root_mem
  have e := D.act_ext b (h.mono le_rfl (show a ≤ b from tip ij).1) (visor_label w b.val.root_mem) (by
    intro z good
    change visor (turn γ w) j z = visor w i z
    unfold visor
    rw [← good_single (different ij) good]
    congr 1
    apply propext
    rw [show cell F v (z j) = turn (F.res (z j * (z i)⁻¹)) (cell F v (z i)) by
      rw [←cell_mul,inv_mul_cancel_right], (turn_injective _).eq_iff])
  rw [spot,step, ← pap_comp,Sheet.act_move _ _ _ h,e,pap_comp,spot]

private lemma coeff_spot {a} (f : M ⟶ M) (w : Cell F v) (x : Val D a M) :
    spot w (coeff f x) = coeff f (spot w x) := by
  unfold spot coeff
  have h := visor_label (M:=M) w a.val.root_mem
  rw [← Sheet.act_const, ← pap_comp, ← pap_comp, D.act_act _ (.const _) h, D.act_act _ h (.const _)]
  congr 3
  funext p
  rw [visor]
  split <;> simp

variable {δ : ℝ}

private lemma tap_map (d : 0 < δ) (ij : i ≠ j) (γ : F.G) (f : M ⟶ M)
    (x : T ⟶ Pro.const.obj (Vert D v i M)) (y : T ⟶ Pro.const.obj (Vert D v j M))
    (a : El T → Thread D M)
    (eq : ∀ t p, Span δ p →
      step (ltoe j γ p) (ap x t) = tap _ (a t) + coeff f (step (tip ij) (ap y t))) :
    ∃ b : T ⟶ Wire D M, ∀ t, ap b t = a t := by
  obtain ⟨p,s,mass⟩ := exists_near (by linarith : 0 < δ / 3) F (D.width j)
  let u := B.localArc (v:=v) i j γ p
  refine fit_map (Pro.const.map (D.tap u M)) ?_
    (x ≫ Pro.const.map ((move le_rfl le_rfl (ltoe ..)).app M) -
      y ≫ Pro.const.map ((move le_rfl le_rfl (tip ij)).app M) ≫ Pro.const.map ((D.V u).map f)) a ?_
  · intro z e
    apply tap_arc (see:=sees_local (v:=v)) (s:=short_local) ij (tap_injective ..) (mass γ)
    rw [map_zero]
    exact e
  · intro t
    rw [ap_sub,ap_comp,ap_comp,ap_comp,eq_sub_iff_add_eq]
    exact (eq t p (s.span (by linarith))).symm

private lemma match_spot (d : 0 < δ) (ij : i ≠ j) (γ : F.G) (f : M ⟶ M)
    (w : Cell F v) (co : Pro.const.essImage T)
    (x : T ⟶ Pro.const.obj (Vert D v i M)) (y : T ⟶ Pro.const.obj (Vert D v j M))
    (eq : ∀ t p, Span δ p →
      step (ltoe j γ p) (ap x t) = coeff f (step (tip ij) (ap y t)))
    (hw : ∀ t, Blank (turn γ w) (i:=j) (ap y t)) (t : El T) :
    spot (a:=B.vertex i) w (ap x t) = 0 := by
  obtain ⟨_,⟨e⟩⟩ := co
  obtain ⟨u,rfl⟩ := surjective_ap e.hom t
  obtain ⟨a,ea⟩ := Pro.const.map_surjective
    (e.hom ≫ x ≫ Pro.const.map (D.act (B.vertex i) (visor w i)))
  obtain ⟨b,eb⟩ := Pro.const.map_surjective
    (e.hom ≫ y ≫ Pro.const.map (D.act (B.vertex j) (visor (turn γ w) j)) ≫
      Pro.const.map ((D.V _).map f))
  have ha u : pap a u = spot (a:=B.vertex i) w (ap x (ap e.hom u)) := by
    rw [← ap_const,ea,ap_comp,ap_comp]; rfl
  have hb u : pap b u = coeff f (spot (a:=B.vertex j) (turn γ w) (ap y (ap e.hom u))) := by
    rw [← ap_const,eb,ap_comp,ap_comp,ap_comp]; rfl
  rw [← ha, match_zero d ij γ (turn γ w) a b ?_ ?_, pap_zero]
  · intro t p s
    rw [ha,hb,step_spot (ltoe ..) rfl,eq _ p s, ← coeff_step,tip_spot ij,coeff_spot]
  · intro t
    rw [hb]
    exact Deep.coeff (hw _) _

/-- Pin contact via short arcs determines root spot to all depths. -/
lemma contact {δ : ℝ} (d : 0 < δ) (ij : i ≠ j) (γ : F.G) (f : M ⟶ M)
    {T : Book C} (co : Pro.const.essImage T)
    (x : T ⟶ Pro.const.obj (Vert D v i M)) (y : T ⟶ Pro.const.obj (Vert D v j M))
    (a : El T → Thread D M)
    (deep : ∀ u, Deep (a:=B.vertex j) 0 (ap y u))
    (eq : ∀ t p, Span δ p →
      step (ltoe j γ p) (ap x t) = tap _ (a t) + coeff f (step (tip ij) (ap y t)))
    (w : Cell F v) (t : El T) (b : Thread D M)
    (hw : Blank (turn γ w) (ap y t - tap (B.vertex j) b)) :
    spot w (ap x t) = spot w (tap (B.vertex i) (a t + dye f b)) := by
  obtain ⟨B',hB⟩ := blank_map (turn γ w) y deep
  obtain rfl : b = ap B' t := hw.uniq (hB _)
  obtain ⟨A,hA⟩ := tap_map d ij γ f x y a eq
  let X := x - (A + B' ≫ Pro.const.map (D.W.map f.hom)) ≫ Pro.const.map (D.tap (B.vertex i) M)
  let Y := y - B' ≫ Pro.const.map (D.tap (B.vertex j) M)
  have ex u : ap X u = ap x u - tap (B.vertex i) (a u + dye f (ap B' u)) := by
    unfold X; rw [ap_sub,ap_comp,ap_add,hA,ap_comp]; rfl
  have ey u : ap Y u = ap y u - tap (B.vertex j) (ap B' u) := by
    unfold Y; rw [ap_sub,ap_comp]; rfl
  rw [← sub_eq_zero,← map_sub, ← ex]
  refine match_spot d ij γ f w co X Y ?_ ?_ t
  · intro u p s
    rw [ex,ey,map_sub,eq u p s,step_tap,map_add,map_sub,map_sub,step_tap,coeff_tap]
    abel
  · intro u; rw [ey]; exact hB u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
