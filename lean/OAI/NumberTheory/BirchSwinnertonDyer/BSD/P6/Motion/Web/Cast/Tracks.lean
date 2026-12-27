module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Cast.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Cast.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Walks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open _root_.CategoryTheory CategoryTheory P3.Vol Ban Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]
variable {I K D : Type} {W : Ban ℝ P}
variable {A : Base W I} {X Y Z : A.FCat D}

namespace Web

namespace Cast

variable {G : Web P D} {d : G.Cast W}

/-- Given an equivariant split epimorphism, action representatives on
the target lift to representatives on the source satisfying an exact
square on slices. -/
lemma speak_exact {x : (d.kit.raw A).Hom X X} {y : (d.kit.raw A).Hom Y Y}
    {b : G.Arrow Y Y} (hb : d.Speaks y b) (hwb : G.wt A.u 0 b)
    (p : X ⟶ Y) (i : Y ⟶ X) (e : i ≫ p = 𝟙 _)
    (sq : (d.kit.raw A).Equivar p x y) :
    ∃ a, G.wt A.u 0 a ∧ d.Speaks x a ∧ G.post a (run p) = G.pre (run p) b := by
  obtain ⟨a,wa,ha⟩ := d.speaks x
  refine ⟨G.post a (run (𝟙 _ - p ≫ i)) + G.post (G.pre (run p) b) (run i), ?_, ?_, ?_⟩
  · exact (wa.post (run_wt _)).add ((hwb.pre (run_wt _)).post (run_wt _))
  · have h := (ha.post (𝟙 _ - p ≫ i)).add ((hb.pre p).post i)
    rw [Bimod.post_sub, Bimod.post_id, ←Bimod.post_post, sq, sub_add_cancel] at h
    exact h
  · have step : ∀ {X Y Z T : A.FCat D} (a : G.Arrow X Y) (f : Y ⟶ Z) (g : Z ⟶ T),
        G.post (G.post a (run f)) (run g) = G.post a (run (f ≫ g)) :=
      fun _ _ _ => by rw [run_comp,post_comp]
    rw [post_add_e, run_sub, post_sub_v, post_sub_e, step, step, step, e,
      Category.id_comp, Category.assoc,e,Category.comp_id,sub_self,zero_add,run_id,post_id]

lemma exact_coord {x : (d.kit.raw A).Hom X X}
    (p : X ⟶ A.wire D) (i : A.wire D ⟶ X) (e : i ≫ p = 𝟙 _)
    (sq : (d.kit.raw A).Equivar p x (d.kit.mask A (ScaledMSize.const 1))) :
    let obs : VH (field X) (fun _ => W) := fun q => run p q ≫ π _ ()
    ∃ a, G.wt A.u 0 a ∧ d.Speaks x a ∧ G.post a obs = G.pre obs (fun q => d.m q.2) := by
  obtain ⟨a,wa,ha,s⟩ := speak_exact (d.speaks_mask _) (d.bar_wt _) p i e sq
  refine ⟨_,wa,ha,?_⟩
  funext q
  have h := congrFun s q
  dsimp only [post,pre,bar] at *
  rw [comp_over, ←Category.assoc,h,Category.assoc,diag_π,comp_over,Category.assoc]

set_option maxHeartbeats 30000

private lemma drift {X Y : ℕ × D → Ban ℝ P} {F : VH X Y} {obs : VH X (fun _ => W)}
    {a : G.EOp X X} {b : G.EOp Y Y}
    (fin : ∀ x, (X x).Finite) (wf : vwt (testBase W).u 0 F)
    (wa : G.wt (testBase W).u 0 a) (wb : G.wt (testBase W).u 0 b)
    (pr : G.post a obs = G.pre obs (fun x => d.m x.2))
    (h : G.Quiet (testBase W).u (rate (testBase W)) (G.post a F - G.pre F b)) :
    d.Drift F obs := by
  obtain ⟨S,T,c,B,rk⟩ := h.pass (Poly.refl _)
  refine ⟨wf, a,b,wa,wb,pr,fun i j p => S (i,j,p),fun i j p => T (i,j,p),
    c.wt,B,fun N J le => ?_⟩
  have k (p : D) := rk (N,J,p) (by simpa [testBase, abs_of_nonneg (ell_nonneg _)] using le)
  exact ⟨fun p => (k p).1.codim (fin _),fun p => (k p).2⟩

lemma drift_eqv {X Y : (testBase W).FCat D}
    {x : (d.kit.raw _).Hom X X} {y : (d.kit.raw _).Hom Y Y}
    (h : W.Finite) (F : X ⟶ Y)
    (sq : (d.kit.raw _).Equivar F x y)
    (p : X ⟶ (testBase W).wire D) (i : (testBase W).wire D ⟶ X) (e : i ≫ p = 𝟙 _)
    (obs : (d.kit.raw _).Equivar p x (d.kit.mask _ (ScaledMSize.const 1))) :
    d.Drift (run F) (fun q => run p q ≫ π _ ()) := by
  obtain ⟨a,wa,ha,pr⟩ := exact_coord p i e obs
  obtain ⟨b,wb,hb⟩ := d.speaks y
  exact drift (fun _ => finite_pi_iff.mpr fun _ => h) (run_wt F) wa wb pr
    ((ha.square_iff hb ..).mp sq)

section
variable {m : I × D → Log.Shape} (hm : (A.arch D).Size (1+m))

lemma obs_run :
    (fun q => run (A.obs hm) q ≫ π _ ()) = fun _ => π _ (.inl ()) := by
  funext q
  apply pi_ext'
  intro j
  rw [run, ι_matrixPi_π]
  cases j <;> simp [Base.obs]
  erw [_root_.ite_eq_left rfl]
  erw [ι_π]
  rfl

end

lemma tracks {m : ℕ × D → Log.Shape} {F : MF (fun _ => End W) (1+m) (1+m)}
    (h : W.Finite) (hf : Tracks d.kit (testBase W) F) :
    d.Drift (fun q => matrixPi (F q)) (fun _ => π _ (.inl ())) := by
  obtain ⟨good,x,y,sq,pr⟩ := hf
  have t := drift_eqv h _ sq ((testBase W).obs good.row) (FMat.insert _ _ (fun _ => Sum.inl))
    (FMat.insert_select (fun _ => Sum.inl_injective)) pr
  rw [obs_run] at t
  exact t

end Cast
end Web
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
