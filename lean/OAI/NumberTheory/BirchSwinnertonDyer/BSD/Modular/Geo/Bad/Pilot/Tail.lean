module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.FullChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Pilot.Scene

/-!
# Averages on inner residue curves

Here we prove FGeo for an abstract pilot under the full-level
geometry hypotheses. Besides chart and graph tests, this crucially
uses orbits of the scaled residue frames, together with liftability
and separation of residue embeddings.

For the resulting tame inertia relations on full-level Kummer classes,
see [`Bad.singer_geoF`](../../Results.lean).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

namespace Pilot
open DL Pole Sheet
open scoped LocalIntAlgebra

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
variable {p : Pilot q L} {S : Finset (kq q)} {v : Widget q L}

private lemma prox_of_red {g : L → L} (hg : ∀ a, v (g a) = v a)
    (hr : ∀ a, red (v.pt a) = red (v.pt (g a))) : v.Prox g id := by
  refine ⟨hg,fun a ha => ?_⟩
  rw [id_eq,← v.norm_pt,map_sub,(red_self _).close (red_self _)]
  · exact (hr a).symm
  · rw [v.norm_pt]; exact ha
  · rw [v.norm_pt, ← hg]; exact ha

/-- One profile, handling all three averaging tests. -/
private structure Target (p : Pilot q L) (v : Widget q L) where
  r : Res v.K
  D : Profile q (kq q) r
  i : Res v.K →ₐ[kq q] Res (ProbeField q)
  compat : ∀ n g j, D.Match (tameRoot p.tame) n g i j →
    (∀ a, v (p.op n g a) = v a) ∧
      ∀ a, j (red (v.pt a)) = i (red (v.pt (p.op n g a)))

private lemma op_proj (ht : Projects p.t) (n g) :
    p.op n g (proj S p.t) = proj S p.t := by
  rw [proj_semi S (p.op_above n g) (p.op_inertia _) ht,p.op_t]

private lemma silent (hc : FullCover p.t S p.Frames) (ht : Projects p.t)
    {m : ℕ} (hm : ¬ q.val ∣ m) {x : Kum m L} (hx : Hidden q p.t x)
    (hv : v.Gauss (proj S p.t)) (T : Target p v) {c n : ℕ} {g : HQ q}
    (test : T.D.Test (tameRoot p.tame) c n g) :
    v.Silent (p.loop c n g x) := by
  rw [loop_op]
  obtain ⟨b,hb⟩ := test.parameter
  refine (hc.guarded ht).tail (projects S ht) hm (p.op_inertia n) (p.op_above n g)
    (op_proj ht n g) hx.clean (fun v _ => hx.silent v) hv c ?_ b T.i ?_
  · obtain ⟨hp,hq⟩ := T.compat _ _ _ (test.cycle T.i)
    rw [op_pow]
    exact prox_of_red hp (fun _ => T.i.injective (hq _))
  · intro j hj
    obtain ⟨k,hk⟩ := hb T.i j hj.symm
    exact ⟨k, by rw [op_pow]; exact T.compat _ _ _ hk⟩

private lemma target_of_frame {b : L} (hb : Projects b) (hv : v.Gauss b)
    {α : Sheet q →+* v.K} (h : Pointed α) (hw : α (w q) / delta q v.K = v.pt b)
    (f : Frame p.Frames v.pt.toRingHom α) : Nonempty (Target p v) := by
  obtain ⟨i,hi,-⟩ := hv.anchor hb _ (ProbeField.fresh_z q)
  have h' : Inner α (red (v.pt b)) :=
    ⟨h,by rw [hw]; exact red_self hv.fresh.norm.le⟩
  refine ⟨⟨_,f.profile h',Res.mapAlg i hi, ?_⟩⟩
  intro n g r hr
  have ho : p.Frames (p.op n g).toRingHom g := ⟨n,rfl⟩
  obtain ⟨u,hu,hl⟩ := f.match_map h' hi ho r hr
  obtain ⟨j,ha,hj,he,hjr⟩ := hv.reanchor hb (p.op_inertia n) r u hu
  have heq : ∀ a, i (v.pt (p.op n g a)) = j (v.pt a) := by
    refine DFunLike.congr_fun (hl j hj ?_ ?_ (by rw [hw,he]) ?_)
    · intro a
      obtain ⟨c,rfl⟩ := (atPlace q).surjective a
      rw [from_arch,ha,← atPlace_atGal,from_arch]
    · intro x
      obtain ⟨y,rfl⟩ := redHom_surjective _ x
      rw [← (red_int y).eq, Res.map_red,hjr]
    · intro c
      change i (v.pt (p.op n g _)) = j (v.pt _)
      rw [p.op_above, v.pt.commutes,v.pt.commutes, ha]
      rw [← from_arch q, i.commutes, from_arch]
  constructor
  · intro a
    rw [← v.norm_pt,← hi,heq,hj,v.norm_pt]
  · intro a
    rw [Res.mapAlg_red,heq,hjr]

/-- Zooming at x is itself projection change affinely. -/
private lemma zoomed {t : L} (ht : Projects t) (v : Widget q L) (x : kq q) :
    ∃ b, Projects b ∧ v.pt b = zoom x (v.pt t) := by
  let a := (atPlace q).symm (delta q (Cp q))
  have hn : a ≠ 0 := (map_ne_zero _).mpr (delta_ne _ _)
  let i := algebraMap ℂ L
  refine ⟨(t - i (ac x)) * i (a⁻¹), ht.change ?_, ?_⟩
  · intro c
    have hu := (ht.unit (ac x + c*a)).mul ((inv_ne_zero hn).isUnit.map i)
    rw [map_add,← sub_sub,sub_mul,← map_mul,mul_assoc,mul_inv_cancel₀ hn,mul_one] at hu
    exact hu
  · rw [map_mul,map_sub,v.pt.commutes,v.pt.commutes,ac_tl,map_inv₀,
      ← from_arch q, RingEquiv.apply_symm_apply,delta_base,zoom,div_eq_mul_inv]

private lemma target (hc : FullCover p.t S p.Frames) (ht : Projects p.t)
    (hv : v.Gauss (proj S p.t)) (hn : ¬ v.Gauss p.t) : Nonempty (Target p v) := by
  obtain ⟨x,hx,hz⟩ := tail ht hv hn
  obtain ⟨b,hb,he⟩ := zoomed ht v x
  have hs := (zoom_le.mp hz.norm.le).trans_lt (delta_lt _ _)
  obtain ⟨α,h,hw⟩ := exists_sheet (q := q) _ hs
  obtain ⟨f⟩ := hc.full x hx v.pt.toRingHom α (by rw [h.spot,hw,add_sub_cancel]; rfl)
  exact target_of_frame hb (Widget.gauss_pt.mpr (he.symm ▸ hz)) h (by rw [he,hw]; rfl) f

variable {N : HQ q}

lemma scene (hc : FullCover p.t S p.Frames) (ht : Projects p.t)
    (hN : (tameRoot p.tame).Companion N) :
    p.Scene (proj S p.t) N where
  fix := op_proj ht
  level _ hv := hv.level ht
  tails hm _ hx _ hv hn := by
    obtain ⟨T⟩ := target hc ht hv hn
    exact ⟨silent hc ht hm hx hv T (T.D.unipotent _),
      silent hc ht hm hx hv T (T.D.scalar _),
      silent hc ht hm hx hv T (T.D.torus _ hN)⟩
  row hm _ _ n h x hx hr := (hc.guarded ht).row (projects S ht) hm
    (fun i => p.op (n i) (h i)) (fun _ => ⟨_,p.op_inertia _,p.op_above _ _⟩)
    (fun _ => op_proj ht _ _) x (fun i => (hx i).clean) (fun i => (hx i).silent)
    (fun v _ => hr v)

theorem fGeo [IsArtinianRing L] (hc : FullCover p.t S p.Frames) (ht : Projects p.t)
    (hN : (tameRoot p.tame).Companion N) {a}
    (ho : ProxOuter p.D p.t p.T a) : FGeo p.D p.T a N :=
  (scene hc ht hN).finish ho

end Pilot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
