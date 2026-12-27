module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNorm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SeedMetric

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

open CategoryTheory
open scoped Analytic

variable {K F : Type} [Field K] [NormedField F] {f : K →+* F}
  {A B C D : GS K} {P : Biext A B}

private lemma four_zero {I : Type} (u : I → ℝ) (h : ∀ x, ∃ y, u y = 4 * u x)
    (b : ∃ c, ∀ x, |u x| ≤ c) (x) : u x = 0 := by
  let : Nonempty I := ⟨x⟩
  let t := ⨆ i, |u i|
  have le (i) : |u i| ≤ t :=
    le_ciSup ⟨_, Set.forall_mem_range.mpr b.choose_spec⟩ i
  have : t ≤ t / 4 := by
    refine ciSup_le fun i => ?_
    obtain ⟨y,e⟩ := h i
    have hy := le y
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hy
    linarith
  exact abs_nonpos_iff.mp ((le x).trans (by linarith))

/-- Fixed point condition: doubling quadruples it; plus boundedness on arrays. -/
structure Fixed (P : Biext A B) (f : K →+* F) (w : (P.obj f).E → ℝ) : Prop where
  smul (a : Fˣ) (x) : w (a • x) = Real.log ‖(a : F)‖ + w x
  quad (x) : w ((P.obj f).quad x) = 4 * w x
  tame (I : Type) (x) : (Album.single f I).Tame
    (fun i => w (P.map ((Album.single f I).ev i) ((Album.single f I).comm i) x))

namespace Fixed

variable {v w : (P.obj f).E → ℝ}

lemma flip (h : P.Fixed f w) : P.flip.Fixed f w where
  smul := h.smul
  quad x := (congrArg w ((P.obj f).quad_flip x)).trans (h.quad _)
  tame := h.tame

lemma unique [A.IsAV] [B.IsAV] (h : P.Fixed f v) (k : P.Fixed f w) : v = w := by
  funext x
  refine sub_eq_zero.mp (four_zero (fun x => v x - w x)
    (fun x => ⟨(P.obj f).quad x, by rw [h.quad,k.quad,mul_sub]⟩) ?_ x)
  let I := (P.obj f).E
  obtain ⟨y,e⟩ := P.scaled_album (Album.single f I) id
  apply (Album.tame_single f _).mp
  refine ((h.tame I y).sub (k.tame I y)).congr fun i => ?_
  obtain ⟨a,hx⟩ := e i

  conv => rhs; rw [show i = _ from hx]
  rw [h.smul,k.smul,add_sub_add_left_eq_sub]

def gap (v : (P.obj f).E → ℝ) (x y) := v ((P.obj f).h.add x y) - (v x + v y)

lemma gap_smul (h : P.Fixed f v) {x y} (e : (P.obj f).snd x = (P.obj f).snd y) (a b : Fˣ) :
    gap v (a • x) (b • y) = gap v x y := by
  unfold gap
  rw [(P.obj f).h_add_smul a b e, h.smul,h.smul,h.smul, Units.val_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr a.ne_zero) (norm_ne_zero_iff.mpr b.ne_zero)]
  ring

lemma gap_quad (h : P.Fixed f v) {x y} (e : (P.obj f).snd x = (P.obj f).snd y) :
    gap v ((P.obj f).quad x) ((P.obj f).quad y) = 4 * gap v x y := by
  unfold gap
  rw [← (P.obj f).quad_h e, h.quad,h.quad,h.quad]
  ring

lemma gap_tame [A.IsAV] [B.IsAV] (h : P.Fixed f v) {I : Type}
    (x y : I → (P.obj f).E) (e : ∀ i, (P.obj f).snd (x i) = (P.obj f).snd (y i)) :
    (Album.single f I).Tame (fun i => gap v (x i) (y i)) := by
  let M := Album.single f I
  obtain ⟨a,ha⟩ := A.lift_album M (fun i => (P.obj f).fst (x i))
  obtain ⟨b,hb⟩ := A.lift_album M (fun i => (P.obj f).fst (y i))
  obtain ⟨c,hc⟩ := B.lift_album M (fun i => (P.obj f).snd (x i))
  obtain ⟨X,rfl,rfl⟩ := P.frame_album M a c
  obtain ⟨Y,rfl,E⟩ := P.frame_album M b ((P.obj _).snd X)
  refine ((h.tame I ((P.obj _).h.add X Y)).sub
    ((h.tame I X).add (h.tame I Y))).congr fun i => ?_
  rw [P.map_h _ _ E.symm]
  let xi := P.map (M.ev i) (M.comm i) X
  let yi := P.map (M.ev i) (M.comm i) Y
  change gap v xi yi = _
  obtain ⟨r,hr⟩ := ((P.obj f).torsor (x:=x i) (y:=xi)
    (by simpa [xi] using! (ha i).symm) (by simpa [xi] using! (hc i).symm)).exists
  obtain ⟨s,hs⟩ := ((P.obj f).torsor (x:=y i) (y:=yi)
    (by simpa [yi] using! (hb i).symm)
    (by simpa [yi, E] using! (e i).symm.trans (hc i).symm)).exists
  rw [← hr, ← hs,h.gap_smul (by simp [xi,yi,E])]

lemma horiz [A.IsAV] [B.IsAV] (h : P.Fixed f v) {x y}
    (e : (P.obj f).snd x = (P.obj f).snd y) :
    v ((P.obj f).h.add x y) = v x + v y := by
  let G := P.obj f
  let I := {z : G.E × G.E // G.snd z.1 = G.snd z.2}
  refine sub_eq_zero.mp (four_zero (fun i : I => gap v i.val.1 i.val.2) ?_ ?_ ⟨(x,y),e⟩)
  · rintro ⟨⟨a,b⟩, (E : G.snd a = G.snd b)⟩
    exact ⟨⟨(G.quad a,G.quad b),by simp only [G.snd_quad,E]⟩, h.gap_quad E⟩
  · exact (Album.tame_single f _).mp (h.gap_tame _ _ fun i => i.property)

lemma isLogNorm [A.IsAV] [B.IsAV] (h : P.Fixed f v) : (P.bc f).IsLogNorm v where
  smul := h.smul
  horiz := h.horiz
  vert := h.flip.horiz
  bdd {I} x := by
    change ∃ c, ∀ i : I, |v (P.map (f:= (bddArrays.const I F).comp f) (g:=f)
      (bddArrays.evalRingHom i) rfl x)| ≤ c
    apply (Album.tame_single f _).mp
    refine (h.tame I (P.map (f:=(bddArrays.const I F).comp f) (Album.ofBdd f I) rfl x)).congr
      fun i => ?_
    rw [P.map_map]
    rfl

lemma of_isLogNorm (h : (P.bc f).IsLogNorm v) : P.Fixed f v where
  smul := h.smul
  quad x := by
    change v (((P.bc f).obj (.id F)).quad x) = _
    rw [FrameGrid.quad, h.vert rfl, h.horiz rfl]
    ring
  tame I x := by
    apply (Album.tame_single f _).mpr
    let y := P.map (g:=(bddArrays.const I F).comp f) (Album.toBdd f I) rfl x
    obtain ⟨c,hc⟩ := h.bdd y
    refine ⟨c,fun i => ?_⟩
    have : |v (P.map (g:=f) (bddArrays.evalRingHom i) rfl y)| ≤ c := hc i
    unfold y at this
    rw [P.map_map] at this
    exact this

lemma logNorm_eq [A.IsAV] [B.IsAV] (h : P.Fixed f v) : P.logNorm f = v := by
  have e : ∃ w, (P.bc f).IsLogNorm w := ⟨_,h.isLogNorm⟩
  rw [logNorm, logAtBase,_root_.dite_eq_left e]
  exact (of_isLogNorm e.choose_spec).unique h

end Fixed

section

variable [A.IsAV] [B.IsAV]

lemma Seed.tate_fixed (H : P.Seed) : P.Fixed f (H.tate.val f) where
  smul := H.tate.smul f
  quad := H.limit_quad f
  tame I := H.tate.tame (Album.single f I)

variable (P)

lemma logNorm_fixed (f : K →+* F) : P.Fixed f (P.logNorm f) := by
  obtain ⟨H⟩ := P.seed_nonempty
  rw [H.tate_fixed.logNorm_eq]
  exact H.tate_fixed

theorem continuous_logNorm_impl (f : K →+* F) : Continuous (P.logNorm f) := by
  obtain ⟨H⟩ := P.seed_nonempty
  rw [H.tate_fixed.logNorm_eq]
  exact H.tate.continuous f

theorem logNorm_tame (M : Album K) (x) :
    M.Tame (fun i => P.logNorm _ (P.map (M.ev i) (M.comm i) x)) := by
  obtain ⟨H⟩ := P.seed_nonempty
  exact (H.tate.tame M x).congr fun i => by rw [H.tate_fixed.logNorm_eq]

end

theorem existsUnique_isLogNorm_impl {A B : GS F} [A.IsAV] [B.IsAV] (P : Biext A B) :
    ∃! v, P.IsLogNorm v :=
  ⟨P.logNorm (.id F), (P.logNorm_fixed (.id F)).isLogNorm,
    fun _ h => (Fixed.of_isLogNorm (P := P) (f:=.id F) h).logNorm_eq.symm⟩

variable [A.IsAV] [B.IsAV] [C.IsAV] [D.IsAV]

theorem logNorm_map_impl (P : Biext A B) {L : Type} [NormedField L] {g : K →+* L}
    (i : F →+* L) (e : i.comp f = g) (hi : ∀ a, ‖i a‖ = ‖a‖) (x) :
    P.logNorm g (P.map i e x) = P.logNorm f x := by
  subst g
  let g := i.comp f
  have h := P.logNorm_fixed g
  suffices hv : P.Fixed f (fun x => P.logNorm g (P.map i rfl x)) from
    (congrFun hv.logNorm_eq x).symm
  constructor
  · intro a x
    rw [P.map_smul,h.smul, Units.coe_map]
    exact congrArg (fun t => Real.log t + _) (hi a)
  · intro x
    rw [P.map_quad,h.quad]
  · intro I x
    let M := Album.single f I
    let N := Album.single g I
    let j : M.R →+* N.R := {
      toFun := fun a => ⟨fun t => i (M.ev t a), (M.bound a).imp (fun _ ha t =>
        (hi _).trans_le (ha t))⟩
      map_zero' := N.ext (fun _ => map_zero i)
      map_one' := N.ext (fun _ => map_one i)
      map_add' := fun _ _ => N.ext (fun t => map_add i _ _)
      map_mul' := fun _ _ => N.ext (fun t => map_mul i _ _) }
    have k : j.comp M.base = N.base := rfl
    have h' := h.tame I (P.map j k x)
    simp_rw [P.map_map] at h' ⊢
    exact h'

namespace Adjoint

variable {Q : Biext C D} {a : A ⟶ C} {b : D ⟶ B} (u : P.Adjoint Q a b)

lemma tame (M : Album K) (x : ∀ i, (P.obj (M.embed i)).E)
    (y : ∀ i, (Q.obj (M.embed i)).E)
    (h : ∀ i, (u.graph _).rel (x i) (y i)) :
    M.Tame (fun i => P.logNorm _ (x i) - Q.logNorm _ (y i)) := by
  obtain ⟨c,hc⟩ := A.lift_album M (fun i => (P.obj _).fst (x i))
  obtain ⟨d,hd⟩ := D.lift_album M (fun i => (Q.obj _).snd (y i))
  obtain ⟨X,rfl,eX⟩ := P.frame_album M c (b.app _ d)
  obtain ⟨Y,rfl,E⟩ := ((u.graph _).forth X d eX).exists
  refine ((P.logNorm_tame M X).sub (Q.logNorm_tame M Y)).congr fun i => ?_
  let f := M.embed i
  let xi := P.map (M.ev i) (M.comm i) X
  let yi := Q.map (M.ev i) (M.comm i) Y
  let G := u.graph f
  change P.logNorm f xi - Q.logNorm f yi = _
  have e : G.rel xi yi := u.naturality _ _ E
  have ey : (Q.obj f).snd yi = (Q.obj f).snd (y i) := (Q.snd_map ..).trans (hd i)
  have k := G.snd (h i)
  obtain ⟨r,hr⟩ := ((P.obj f).torsor (x:=x i) (y:=xi)
    ((P.fst_map ..).trans (hc i)).symm (by rw [G.snd e,ey]; exact k)).exists

  have he := G.smul r e
  rw [hr] at he
  have hr' : r • yi = y i := (G.forth _ _ k).unique
    ⟨((Q.obj f).snd_smul ..).trans ey, he⟩ ⟨rfl, h i⟩
  rw [← hr,← hr',(P.logNorm_fixed f).smul,(Q.logNorm_fixed f).smul, add_sub_add_left_eq_sub]

theorem logNorm_eq_impl {x y} (e : (u.graph f).rel x y) :
    P.logNorm f x = Q.logNorm f y := by
  let I := {z : (P.obj f).E × (Q.obj f).E // (u.graph f).rel z.1 z.2}
  refine sub_eq_zero.mp (four_zero (fun i : I => P.logNorm f i.val.1 - Q.logNorm f i.val.2)
    ?_ ?_ ⟨(x,y),e⟩)
  · rintro ⟨⟨s,t⟩,h⟩
    have v := (u.graph f).add_h h h rfl
    refine ⟨⟨((P.obj f).quad s,(Q.obj f).quad t),(u.graph f).add_v v v rfl⟩,?_⟩
    exact (congrArg₂ _ ((P.logNorm_fixed f).quad _) ((Q.logNorm_fixed f).quad _)).trans
      (mul_sub ..).symm
  · exact (Album.tame_single f _).mp (u.tame (Album.single f I) _ _ (fun i => i.property))

end Adjoint

variable (P) (M : Album K)

/-- Array compactness for frames of bounded log norm, given the lift of the base. -/
theorem lift_album (x : ∀ i, (P.obj (M.embed i)).E)
    (h : M.Tame (fun i => P.logNorm _ (x i)))
    (a : A.pt M.base) (b : B.pt M.base)
    (ha : ∀ i, A.map (M.ev i) (M.comm i) a = (P.obj _).fst (x i))
    (hb : ∀ i, B.map (M.ev i) (M.comm i) b = (P.obj _).snd (x i)) :
    ∃ y, (P.obj _).fst y = a ∧ (P.obj _).snd y = b ∧
      ∀ i, P.map (M.ev i) (M.comm i) y = x i := by
  obtain ⟨y,rfl,rfl⟩ := P.frame_album M a b
  let z (i) := P.map (M.ev i) (M.comm i) y
  have e (i) : ∃ r : (M.F i)ˣ, r • z i = x i :=
    ((P.obj _).torsor (by simp [z,ha]) (by simp [z,hb])).exists
  choose r er using e
  have t := (h.sub (P.logNorm_tame M y))
  have t' : M.Tame (fun i => Real.log ‖(r i : M.F i)‖) := by
    refine t.congr fun i => ?_
    rw [← er,(P.logNorm_fixed _).smul]
    exact add_sub_cancel_right ..
  obtain ⟨s,hs⟩ := M.lift_unit _ t'
  exact ⟨s • y, (P.obj _).fst_smul .., (P.obj _).snd_smul ..,
    fun i => by rw [P.map_smul, hs]; exact er i⟩

open Filter

/-- Outside finitely many labels, all logs lie in the log value group. -/
theorem eventually_logNorm :
    ∀ᶠ v in cofinite, ∀ i, M.v i = v → ∀ x, ∃ a : (M.F i)ˣ,
      Real.log ‖(a : M.F i)‖ = P.logNorm (M.embed i) x := by
  let N := M.reindex (fun z : Σ i, (P.obj (M.embed i)).E => z.1)
  obtain ⟨y,e⟩ := P.scaled_album N (fun z => z.2)
  obtain ⟨c,h⟩ := P.logNorm_tame N y
  have : ∀ᶠ v in cofinite, c v = 0 := c.hasFiniteSupport
  filter_upwards [this] with v hv
  rintro i rfl x
  obtain ⟨a,ha⟩ := e ⟨i,x⟩
  have hh := abs_nonpos_iff.mp ((h ⟨i,x⟩).trans_eq hv)
  exact ⟨a, ((congrArg (P.logNorm _) ha).trans
    (((P.logNorm_fixed _).smul a _).trans ((add_eq_left).mpr hh))).symm⟩

lemma tame_const (x : (P.obj (.id K)).E) :
    M.Tame (fun i => P.logNorm (M.embed i) (P.map (M.embed i) rfl x)) := by
  refine (P.logNorm_tame M (P.map M.base rfl x)).congr fun _ => ?_
  rw [P.map_map]
  rfl

lemma tame_finite (x : M.I → (P.obj (.id K)).E) (h : (Set.range x).Finite) :
    M.Tame (fun i => P.logNorm (M.embed i) (P.map (M.embed i) rfl (x i))) := by
  choose c hc using fun y => P.tame_const M y
  obtain ⟨t,ht⟩ := (h.image c).bddAbove
  exact ⟨t, fun i => (hc (x i) i).trans ((ht ⟨x i, Set.mem_range_self _, rfl⟩) _)⟩

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
