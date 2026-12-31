module

public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Duet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Listen
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps

/-!
# Isometry along a chord

Local mechanism of P5 `axes:overlap`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

variable {G : Geo finiteKit} {A : Lab finiteKit} {D : ALab finiteKit}
  {x y u : State G D.lab}

/-- With a separate source of the second digit, emitting
lets us pass from the first listener to the second. -/
private lemma two_ears (h : Emit D (.id _) x y) (z : A → D) :
    ∃ e : Gate ((A.prod D.lab).prod D.lab) ((A.prod D.lab).prod D.lab),
      (∀ i, (e i).1.2 = i.1.2 + i.2) ∧
      push e (listen D z x ⊗ₑ y) = listen D z y ⊗ₑ x := by
  let e : Gate ((A.prod D.lab).prod D.lab) ((A.prod D.lab).prod D.lab) :=
    ⟨{ toFun := fun ((a,b),d) => ((a,b+d),b+z a)
       invFun := fun ((a,c),u) => ((a,u-z a),c-(u-z a))
       left_inv := by rintro ⟨⟨_,_⟩,_⟩; simp
       right_inv := by rintro ⟨⟨_,_⟩,_⟩; simp }, True.intro⟩
  refine ⟨e,fun _ => rfl,?_⟩
  let f (i : (A.prod D.lab).prod D.lab) : D.lab.prod D.lab :=
    (i.1.2 + z i.1.1,i.2)
  have g := tile_gen f (shear D (.id _)) (x ⊗ₑ y)
  rw [h,tile_tens,tile_tens] at g
  rw [← tile_iff_push,tile_tens,tile_tens,tile_listen,tile_listen,mul_assoc,mul_assoc]
  apply congrArg (_ * ·)
  rw [mul_comm (tile _ y)]
  convert g using 3
  · rfl
  · rfl
  · rfl
  · funext i
    change i.1.2 + i.2 + z i.1.1 = i.2 + (i.1.2 + z i.1.1)
    rw [add_comm i.1.2,add_assoc]

lemma listen_mono [Duets] (h : Emit D (.id _) x y) (A : Lab finiteKit) (z : A → D) :
    entropy (.snd ..) (listen D z x) ≤ entropy (.snd ..) (listen D z y) := by
  obtain ⟨e,f,g⟩ := two_ears h z
  let p := Piece.snd A D.lab
  let q := p.comp (.fst _ D.lab)
  have u : Duet (q.pull e) (.snd ..) (p.prod (.all _)) := by
    refine ⟨⟨{ toFun := fun i => (i.1+i.2,i.2)
               invFun := fun i => (i.1-i.2,i.2)
               left_inv := by rintro ⟨_,_⟩; simp
               right_inv := by rintro ⟨_,_⟩; simp }, True.intro⟩,?_⟩
    intro i
    exact Prod.ext (f i).symm rfl
  have := (u.on (listen D z x ⊗ₑ y)).sub
  rw [entropy_prod,entropy_all,entropy_snd,← entropy_push,g] at this
  unfold q at this
  rw [entropy_comp_fst] at this
  exact le_of_add_le_add_right this

lemma listen_interp (z : A → D) (x y : State G D.lab) (a : ℝ) :
    listen D z (interp x y a) = interp (listen D z x) (listen D z y) a := by
  unfold listen
  rw [← push_interp,interp_tens,interp_self]

variable {X Y : State G A} {z : A → D} {t t' : ℝ}

lemma Heard.plus (h : Heard D z t x X) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    Heard D z (t+t') x X := by
  unfold Heard
  rw [← heat_heat _ _ ht ht', h, heat_snd _ _ ht',warm_anchor]

private lemma cross [Duets] (hx : Emit D (.id _) u x)
    (hy : Emit D (.id _) u y) (hu : Struck (listen D z u))
    (a : Struck (listen D z x)) (b : Struck (listen D z y)) (ht : 0 ≤ t) :
    dist (listen D z x) (heat (.snd ..) (listen D z y) t)^2 =
      dist (listen D z x) (listen D z y)^2 + t^2 * rate G D.lab := by
  apply dist_flat_heat_sq _ _ _ ht _ (a.trans b.symm)
  intro r hr
  rw [b]
  apply le_antisymm
  · apply (entropy_interp_le _ _ _ hr.1 hr.2).trans
    rw [a,b,mul_zero,mul_zero,zero_add]
  · rw [← listen_interp]
    have e := hx.interp hy r
    rw [interp_self] at e
    exact hu.ge.trans (listen_mono e A z)

lemma Heard.isometry [Duets] (h : Heard D z t x X) (h' : Heard D z t' y Y)
    (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hx : Emit D (.id _) u x) (hy : Emit D (.id _) u y)
    (hu : Struck (listen D z u)) :
    dist X Y = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  apply le_antisymm (h.dist_times_sq h' ht ht')
  let p := Piece.snd A D.lab
  have a := h.struck ht
  have b := h'.struck ht'
  have n := add_nonneg ht ht'
  have c := CAT0.squared_diagonals (listen D z x) (listen D z y)
    (heat p (listen D z y) (t+t')) (heat p (listen D z x) (t+t'))
  have g := h'.plus ht' ht
  rw [add_comm] at g
  rw [cross hx hy hu a b n, cross hy hx hu b a n,
    dist_comm (listen D z y) (listen D z x),
    dist_comm (listen D z y),
    dist_heat_self_sq p _ n,dist_heat_self_sq p _ n,
    g,h.plus ht ht',dist_tens_tens_right, dist_comm Y,dist_listen] at c
  linarith

lemma heard_zero (z : A → D) (h : 0 ≤ t) :
    Heard D z t (0 : State G D.lab) 0 := by
  unfold Heard listen
  rw [zero_tens_zero,push_zero,← zero_tens_zero,heat_snd _ _ h,zero_warm]

/-- Even when a digit state cannot be heard, it projects to a test
point comparing well with every audible state. -/
lemma hears_near (y : State G D.lab) (z : A → D) (t : ℝ) :
    ∃ Y, ∀ x X, Heard D z t x X → dist Y X ≤ dist y x := by
  refine ⟨(split (tap (listen D z y) t)).1,fun x X h => ?_⟩
  have d := (dist_split_fst_le ..).trans (dist_heat_le (.snd ..)
    (listen D z y) (listen D z x) t)
  rwa [h,split_tens,dist_listen] at d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
