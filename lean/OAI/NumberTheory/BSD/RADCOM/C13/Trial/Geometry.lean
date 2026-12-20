module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Raw
public import OAI.NumberTheory.BSD.RADCOM.Mix.Displace
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Shift
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetMap
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh

/-!
# Net laws of the translated configuration
-/

namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Cones Sheet OAI.NumberTheory.HeckeWeil.AR

section

variable {D : Coh} [D.Here] {Λ : Type*} {l l' : Loom D Λ} {B : Box} {u : ℝ} {S : D.C.Ob}
    {Ps : GoodSet} {sh : Shape} {f : D.G.Arr} {m : Pairing Λ}

lemma Shift.loc [D.TorComplete] (s : Shift l l' B u S sh f)
    (iso : D.SpecIso (goodPlaces D Ps) (l.obj B u * S) (l'.obj B u) f)
    (bun : D.Bundle (l.obj B u)) (sp : D.Bundle S)
    (h : l.Law Ps sh m) {p : Nat.Primes} {d : ℝ} (hp : p ∈ Ps) (hd : 0 ≤ d) :
    (l'.locNet B u p d).Law B sh D.charge (D.r S * (d * l.mult)) m := by
  let v := D.place p
  have ext : v.Extended := D.extended p
  let f' := v.shadow d (l.obj B u * S) (l'.obj B u) f
  have on : f' :ₒ v.red d (l.obj B u * S) ⟶ v.red d (l'.obj B u) := v.shadow_on ..
  have ii : f'.Iso := iso.shadow_iso ⟨p,hp⟩ hd
  have scale := (ii.scaleOn_charge on D.charge).comp (v.scaleOn_right hd bun sp)
  rw [one_mul] at scale

  refine (h.loc B u hp hd).map ?_ scale (v.tor_red hd _).isRankOn
  have rel {x y : D.G.Cut} (hx : x ≤ (D.η.ob (l.obj B u)).full) (eq : shiftCut S f x = y) :
      f'.map (v.spec d (l.obj B u) x * (v.red d S).full) = v.spec d (l'.obj B u) y := by
    have dom := ext.dom ⟨bun,hx⟩
    rw [← eq, ← dom.spec_mul_red_full hd sp]
    exact (iso.spec_map ⟨p,hp⟩ ext hd
      ((dom.mul (sp.dom_full v)).le)).symm
  have g := h.generic B u
  refine ⟨⟨scale.lo, scale.hi, ?_⟩, ?_, ?_⟩
  · intro C hc
    exact rel (g.grid.bound hc).2 (s.box hc)
  · intro i hi k t
    exact rel ((g.fan_y hi).mem k t).2 (s.y hi k t)
  · intro i hi k t
    exact rel ((g.fan_z hi).mem k t).2 (s.z hi k t)

lemma law_of_shift [D.TorComplete] (h : l.Law Ps sh m)
    (rf : l.R.IsRF Ps) (z : D.Bundle l.Z) (rf' : l'.R.IsRF Ps) (sp : D.Bundle S)
    (hs : ∀ B u, ∃ f, Shift l l' B u S sh f ∧
      D.SpecIso (goodPlaces D Ps) (l.obj B u * S) (l'.obj B u) f) :
    l'.Law Ps sh m := by
  have mult : l'.mult = D.r S * l.mult := by
    let C : Box := ⟨default, 1, zero_le_one⟩
    have pos : 0 < C.mass := C.mass_pos.mpr one_pos
    obtain ⟨_,s,-⟩ := hs C 0
    have eq := s.iso.rk_eq
    rw [s.on.src,s.on.tgt,D.rk_eta,D.rk_eta,D.r_mul,Loom.obj,Loom.obj,D.r_mul,D.r_mul,
      rf.rank_S,rf'.rank_S] at eq
    unfold Loom.mult
    apply mul_right_cancel₀ pos.ne'
    linear_combination -eq
  constructor
  · intro B u
    obtain ⟨_,s,-⟩ := hs B u
    rw [mult]
    exact s.generic (h.generic B u)
  · intro B u p d hp hd
    obtain ⟨_,s,iso⟩ := hs B u
    rw [mult,mul_left_comm]
    exact s.loc iso ((rf.bundle_S ..).mul z) sp h hp hd

end

open Mix Translation Cube

namespace Route
variable [EvalTheory] (r : Route)

variable [MarkerAPI] [PacketAPI] [DisplaceAPI]

lemma horizontal :
    ∃ g, r.D.SpecIso (goodPlaces r.D r.Ps) (r.hor r.A * r.H) r.aim.Z g ∧
      ∀ k ∈ zs r.p, ∀ t x,
        g.map (r.horPkt r.A k t x * (r.D.η.ob r.H).full) = r.aim.packZ k t x := by
  have nz : (zs r.p).Nonempty := Finset.card_pos.mp (by rw [card_zs r.spread]; exact r.stock.pos)
  have eq : (hw r.p r.A).onSet (frames r.p).mark = r.ray.onSet (frames r.p).mark := by
    rw [ray, r.spread.rays_mark]
    exact ((HMat.onSet_eq_self_coe ..).mpr (hw_dp r.spread r.Ap).on).trans (hw_eq r.spread _)
  obtain ⟨g,hg⟩ := r.M.displace r.stock.sat (r.hw_ok r.Ap) r.ray_ok nz eq
  rw [← r.hz_obj r.Ap]
  refine ⟨g, hg.toSpecIso.reindex (fun k : {p : Nat.Primes // p ∈ r.Ps} => some k.1), ?_⟩
  intro k hk t x
  rw [← r.hz_pkt r.Ap hk]
  exact hg.packet ((frames_valid r.p).row_unitRow hk) t x

lemma law [LoomTheory] (τ) :
    r.aim.Law r.Ps (shape r.p r.w r.A) (offset r.p τ) := by
  let l := r.src r.w r.A
  have t : Tight r.Ps r.p r.w r.A l := r.src_tight r.wp r.Ap
  refine law_of_shift (t.law τ) t.rf t.bun r.opened.vertical.rf r.neutral.bundle ?_
  intro B u
  obtain ⟨f,hf⟩ := r.opened.path B u
  obtain ⟨g,hg,pk⟩ := r.horizontal
  have fs : r.D.SpecIso (goodPlaces r.D r.Ps) (l.R.S B u) (r.aim.R.S B u) f := hf.spec
  change r.D.SpecIso _ (l.Z * r.H) _ g at hg
  have comb : r.D.SpecIso (goodPlaces r.D r.Ps) (l.obj B u * r.H) (r.aim.obj B u) (f * g) := by
    rw [Loom.obj, mul_assoc]
    exact fs.mul hg (fun _ => r.D.extended _)
  have cross {X Z : r.D.G.Cut}
      (hx : X ≤ (r.D.η.ob (l.R.S B u)).full)
      (hz : Z ≤ (r.D.η.ob l.Z).full) :
      shiftCut r.H (f * g) (X * Z) =
        f.map X * g.map (Z * (r.D.η.ob r.H).full) := by
    rw [shiftCut, mul_assoc, Arr.map_mul_cut]
    · rwa [fs.on.src]
    · rw [hg.on.src, r.D.η.ob_mulT, Ob.full_mul]
      gcongr
  have vert := (fs.iso.scaleOn fs.on).hi
  have hor := (hg.iso.scaleOn hg.on).hi
  rw [r.D.η.ob_mulT, Ob.full_mul] at hor
  refine ⟨f * g, ⟨comb.on, comb.iso, ?_, ?_, ?_⟩, comb⟩
  · intro C _
    exact (cross (t.box B u C) le_rfl).trans (congrArg₂ (· * ·) (hf.box C) hor)
  · intro i hi t' x
    exact (cross (t.y hi B u t' x) le_rfl).trans (congrArg₂ (· * ·) (hf.packet hi t' x) hor)
  · intro k hk t' x
    exact (cross le_rfl (t.z hk t' x)).trans (congrArg₂ (· * ·) vert (pk k hk t' x))

end Route

public theorem geometry [LoomTheory] [MarkerAPI] [PacketAPI] [DisplaceAPI] :
    Geometry := by
  constructor
  intro _ r
  exact r.law

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
