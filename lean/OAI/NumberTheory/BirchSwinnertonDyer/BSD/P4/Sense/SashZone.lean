module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SashDisplay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ZoneExt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ZoneBoard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Extend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push

/-!
# Passing zones through a sash

Last step of the common proof for `PtZone`: from steady tests to
arbitrary tests on one zone, by restriction and detection on
Galois colors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open scoped Kronecker
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {S : Sense R p I} {T : Sense R p J}
variable {x y : Wrd I} {x' y' : Wrd J}
variable {ps rs : List (Cut (STw p I))} {qs us : List (Cut (STw p J))}
variable {e : I ↪ J} {D : Type}
variable {a : x'.ι ≃ x.ι × D} {b : y'.ι ≃ y.ι × D}
variable {l : Pt (S.slot x ps) → Pt (T.slot x' qs)}
variable {m : Pt (S.slot y ps) → Pt (T.slot y' qs)}


variable {z : WZone I} {d : STw p I}
open LegTwist

section
omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
private lemma cuts_eq (z : WZone I) (e : I ↪ J) (p : Nat.Primes) :
    (z.reaxis e).scuts p = (z.scuts p).map (TMap.ofHom (extendHom e)).cut := by
  cases z <;> simp [Subtype.ext_iff]

private lemma well_ext (hz : z.WFAt p) (e : I ↪ J) : (z.reaxis e).WFAt p := by
  cases z with
  | glob => trivial
  | edge => simpa using hz
  | pin => exact hz

private lemma reaxis_slice (z : WZone I) (e : I ↪ J) (L) (t) :
    (z.slice L (t ∘ e)).reaxis e = (z.reaxis e).slice L t := by cases z <;> rfl
end

private lemma proj_eval {f : WOp x y} (hf : f.Heard S rs)
    (h : S.Restr rs ps) (le : STw.ofTT p f.cost ≤ d)
    (v : Pt (S.X x)) :
    (((f.eval S rs).relax le).pt (projPt rs v)).ap (S.res y h) =
      ((f.eval S ps).relax le).pt (projPt ps v) := by
  rw [← projPt_res h v, ← Sat.pt_append, ← Sat.pt_prepend _ (S.res x h)]
  congr 1
  have hd : ((f.eval S rs).relax le).descend (h x) (h y) = (f.eval S ps).relax le := by
    rw [Sat.descend_relax, hf.descend]
  refine Sat.ext fun d e he => ?_
  exact ((Sat.descend_eq_iff ..).mp hd d e he).symm

lemma slice_pt_le (L : Level) (hz : z.WFAt p)
    {v w : Pt (S.slot x (z.scuts p))} (deg : v.deg ≤ w.deg)
    (ht : ∀ t, z.Labels t → ∀ h : S.Restr (z.scuts p) ((z.slice L t).scuts p),
      v.ap (S.res x h) ≤ w.ap (S.res x h)) :
    v ≤ w := by
  refine ⟨deg, Vec.ext ?_⟩
  refine slice_ext (S:=S) (x:=x)
    (((evaluation _ _).obj w.deg) ⋙ sections I _) L hz ?_
  intro t ht' h
  suffices (v.val.ap ((Γ _).map (homOfLE deg))).ap ((Γmap (S.res x h)).app _) =
      w.val.ap ((Γmap (S.res x h)).app _) from congrArg Vec.hom this
  rw [← Vec.ap_comp, (Γmap _).naturality, Vec.ap_comp]
  exact Pt.val_ap_of_le (ht t ht' h)

lemma Sash.compare_zone [Fintype D] [DecidableEq D] (r : Sash e a b l m)
    (rx : QSlot.Regular (S.X x) ps)
    (hz : z.WFAt p)
    (hps : S.Restr (z.scuts p) ps)
    (hqs : T.Restr ((z.reaxis e).scuts p) qs)
    {f : WOp x y} {g : WOp x' y'}
    (hf : f.Ready S) (hg : g.Ready T)
    (kf : ∀ i ∈ f.keys, z.Fits i)
    (kg : ∀ i ∈ g.keys, (z.reaxis e).Fits i)
    (hm : ∀ t, (z.reaxis e).Labels t →
      g.testMat p T.n t = flank a b (f.testMat p T.n (t ∘ e)))
    {d' : STw p J}
    (df : STw.ofTT p f.cost ≤ d) (dg : STw.ofTT p g.cost ≤ d')
    (fee : extendHom e d ≤ d') (v) :
    m (((f.eval S ps).relax df).pt v) ≤ ((g.eval T qs).relax dg).pt (l v) := by
  refine r.compare fee rx (S.regular_zone hz _) ((f.eval S _).relax df) ?_ v
  intro w u test
  have ff := hf.heard_zone kf
  have gg := hg.heard_zone kg
  refine ⟨by rw [← proj_eval ff hps, test, projPt_res], ?_⟩
  rw [← proj_eval gg hqs, ← projPt_res hqs (r.Y u)]
  refine Pt.ap_mono _ ?_
  obtain ⟨L,Lf,Lg⟩ := ((hf.wfAt.eventually_readsAt S.n).and
    (hg.wfAt.eventually_readsAt T.n)).exists
  refine slice_pt_le L (well_ext hz e) (r.proj_fee fee test _) ?_
  intro t ht h
  rw [projPt_res, proj_eval gg h]
  have hz₁ := hz.slice L (t ∘ e)
  have hz₂ := (well_ext hz e).slice L t
  have hf₁ := (Lf.steady_slice kf (t ∘ e)).display hf
  have hg₂ := (Lg.steady_slice kg t).display hg
  obtain ⟨N,hN⟩ : ∃ N : Matrix y.ι x.ι ℤ, f.testMat p S.n (t ∘ e) = N.castInt _ := by
    choose N hN using fun j i => ZMod.intCast_surjective (f.testMat p S.n (t ∘ e) j i)
    exact ⟨N, Matrix.ext (fun j i => (hN j i).symm)⟩
  have hN' : f.testMat p T.n (t ∘ e) = N.castInt _ := by
    rw [← WOp.testMat_cast _ _ _ r.low, hN]
    ext; simp [Matrix.castInt]
  have hcast : (flank a b N).castInt (ZMod (p.val ^ T.n)) =
      flank a b (N.castInt _) :=
    flank_map a b N _ (Int.cast_zero)
  rw [hN] at hf₁
  rw [hm t ht, hN', ← hcast] at hg₂
  refine r.compare_display (S.regular_zone hz₁ _) (T.regular_zone hz₂ _)
    (by rw [← cuts_eq, reaxis_slice])
    (Impl.bright_zone S hz₁) (Impl.bright_zone T hz₂) N
    (hf₁.relax df) (hg₂.relax dg) fee ?_
  rw [← proj_eval ff (S.restr_zone (z.slice_le L (t ∘ e))), test, projPt_res]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
