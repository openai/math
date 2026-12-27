module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Mazur
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.Flex

/-!
# Soundness on clusters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

open Shape.Parameter
namespace Fits
variable {P : p.Point i} {D : SpotChart q} (f : Fits P D)
  {m : ℕ} {χ : Kum m L} {a : L}

lemma sound (ha : χ.Rep a) (z : Kum.map f.send χ = 0) :
    Sound (E q) P m a := by
  obtain ⟨x,e⟩ := (ha.map f.send).zero_iff.mp z
  have c := f.captured D.attached x
  rw [f.read_attached] at c
  exact ⟨_,c,by rw [← map_pow,e,f.send_map]⟩

lemma forward (b : D.shape.Side) {x} (c : Captured (B q) (f.side b) x) :
    D.parameter.incline b x ∈ B q := by
  refine Ambient.fixed (rigidB q).modest fun h hh =>
    (D.parameter.incline b).symm_apply_eq.mp (c _ (hh.conjugate
      (fun _ => D.parameter.incline_B b)) ?_)
  intro a
  refine (D.parameter.incline b).symm_apply_eq.mpr (hh _ ?_)
  change D.parameter.incline b _ ∈ _
  rw [side,f.read_apply,D.parameter.here_face]
  exact D.shape.face_mem _ _

variable {outer : Widget q L → Prop}
include f

lemma guard_sound (hm : ¬q.val ∣ m)
    (guard : D.Guard s outer P.test) (hc : χ.Clean ℂ) (ha : χ.Rep a)
    (hush : ∀ v : Widget q L, v.Gauss s → outer v → v.Silent χ) :
    Sound (E q) P m a := by
  apply f.sound ha
  by_cases d : D.shape = .disk
  · exact Shape.disk_zero hm (hc.map _) d
  obtain ⟨b,h⟩ := f.guard_side guard d
  obtain ⟨x,c,e⟩ := sound_silent hm ha (hush _ (f.side b).gauss_s h)
  refine Shape.face_zero hm (hc.map _) (ha.map _) b (f.forward b c) ?_
  rw [← map_pow,e,side,f.read_apply,D.parameter.here_face]

/-! ### Semilinear action on chart field -/

omit f in
private lemma descend (r : D.parameter.Sheet → ProbeField q)
    (hr : ∀ u v h, Sheet.Takes h u v → h (r u) = r v) :
    ∃ x, ∀ u, u.map x = r u := by
  obtain ⟨x,e⟩ := Ambient.in_range D.shape.modest D.attached.map.toRingHom
    (hr D.attached D.attached)
  refine ⟨x,fun u => ?_⟩
  obtain ⟨h,c⟩ := D.attached.conjugate u
  exact (c x).symm.trans ((congrArg h e).trans (hr _ _ _ c))

variable {τ : Gq q} {g : L ≃+* L}

private lemma action
    (k : D.parameter.Sheet → Move q)
    (hk : ∀ u, Runs τ (k u))
    (comm : ∀ u a, k u (f.read u a) = f.read u (g a)) :
    ∃ T : D.shape.W →+* D.shape.W,
      ∀ u x, u.map (T x) = k u (u.map x) := by
  have ex (x : D.shape.W) : ∃ y, ∀ u, u.map y = k u (u.map x) := by
    refine descend _ (fun u v h c => ?_)
    have hg := (hk v).inv.mul ((Runs.one_iff.mpr c.fixes).mul (hk u))
    rw [one_mul,inv_mul_cancel,Runs.one_iff] at hg
    refine (k v).symm_apply_eq.mp (f.takes (u := u) (v := v) hg ?_ x)
    intro a
    apply (k v).symm_apply_eq.mpr
    change h (k u _) = k v _
    rw [comm,f.carries c,comm]
  choose T e using ex
  have inj : Function.Injective D.attached.map := D.attached.map.injective
  exact ⟨{
    toFun := T
    map_zero' := inj (by simp [e])
    map_one' := inj (by simp [e])
    map_mul' := fun _ _ => inj (by simp [e])
    map_add' := fun _ _ => inj (by simp [e])
  },fun u x => e x u⟩

private lemma quiet_action
    (hi : τ ∈ Iq q) (hg : Above τ g) (fix : g s = s)
    (prox : ∀ v : Widget q L, v.Gauss s → v.Prox g id) :
    ∃ T : D.shape.W →+* D.shape.W,
      D.shape.Quiet T ∧ (∀ a, T (f.send a) = f.send (g a)) ∧
      ∀ a : Cp q, T (algebraMap _ _ a) = algebraMap _ _ (τ • a) := by
  choose k hk comm redh using fun u => attune (f.read u) hi hg fix
    (prox _ (f.read u).gauss_s)
  obtain ⟨T,t⟩ := f.action k (fun u => (hk u).runs) comm
  have inj : Function.Injective D.attached.map := D.attached.map.injective
  refine ⟨T,?_,fun a => inj ((t _ _).trans (comm _ a)),fun a =>
    inj (by rw [t,AlgHom.commutes,(hk _).runs.cp,AlgHom.commutes])⟩
  intro b x norm
  let u := D.parameter.here b
  have nu : ‖u.map x‖ = 1 := (D.parameter.here_norm b _).trans norm
  have r : Red (k u (u.map x)) (red (u.map x)) :=
    ⟨((u.steady (hk u).steady x).trans nu).le,redh _ _ ((f.captured u x).mono EB)⟩
  have e : Red (u.map (T x / x)) 1 := by
    rw [map_div₀,t, ← div_self (red_ne.mpr nu)]
    exact r.div (red_self nu.le) (red_ne.mpr nu)
  rw [Red.close_iff, ← map_one (D.shape.face b), ← map_sub, ← D.parameter.here_norm,
    map_sub,map_one]
  exact Red.close_iff.mp e

lemma thin_sound
    (hm : ¬q.val ∣ m) (thin : D.Thin)
    (hi : IsTameGen τ) (hg : Above τ g) (fix : g s = s)
    (prox : ∀ v : Widget q L, v.Gauss s → v.Prox g id)
    (hc : χ.Clean ℂ) (ha : χ.Rep a)
    (norm : p.Normal q a)
    {r} (e : g a = r ^ m * a) (near : p.Near q r) :
    Sound (E q) P m a := by
  obtain ⟨T,h,t,cp⟩ := f.quiet_action hi.mem hg fix prox
  refine f.sound ha (Mazur.wall hm thin h hi cp (hc.map _) (ha.map _) (r := f.send r)
    (fun b => (f.side_norm ..).trans (norm _ (f.side b).gauss_s))
    (by rw [t,e,map_mul,map_pow]) ?_)
  intro b
  rw [Red.close_iff, ← map_one (D.shape.face b), ← map_sub,
    ← map_one f.send, ← map_sub,f.side_norm]
  exact near _ (f.side b).gauss_s

end Fits
end Projects

namespace Models

open Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i : Spot q}
  {outer : Widget q L → Prop} {m : ℕ} {x : Kum m L}

lemma Guarded.sound (h : Guarded s outer)
    (hm : ¬q.val ∣ m) (hx : x.Clean ℂ)
    (hush : ∀ v, v.Gauss s → outer v → v.Silent x)
    (P : p.Point i) {a} (ha : x.Rep a) : Sound (E q) P m a := by
  obtain ⟨_,f,b⟩ := fits h P
  exact f.guard_sound hm b hx ha hush

namespace Thin

variable {σ : Gq q} {g : L ≃+* L}

private lemma near (hm : 0 < m)
    {v : Widget q L} (prox : v.Prox g id)
    (a : L ≃ₐ[ℂ] L) (pins : ∀ b, v (a b) = v b)
    {b r : L} (n : v b = 1) (e : r^m*b = g b) :
    v (a r * r^(m-1) - 1) < 1 := by
  have z : v (g b) = 1 := (prox.norm _).trans n
  have w : v r = 1 := (pow_left_inj₀ (v.nonneg r) zero_le_one hm.ne').mp (by
    rw [← e,map_mul,n,mul_one,map_pow] at z
    rwa [one_pow])
  have h := red_self (x := v.pt r) ((v.norm_pt _).trans w).le
  let u := red (v.pt r)
  have uz : u ^ m = 1 :=
    ((h.pow m).close Red.one).mp (by
      rw [← map_pow, ← map_one v.pt, ← map_sub, v.norm_pt]
      have d : v (g b - b) < 1 := prox.near b z.le
      rwa [← e,← sub_one_mul,map_mul,n,mul_one] at d)
  obtain ⟨u₀,eu⟩ : u ∈ Set.range (algebraMap (kq q) _) :=
    mem_range_algebraMap_algClosed (IsAlgebraic.of_pow hm (uz.symm ▸ isAlgebraic_one))
  obtain ⟨c,hc⟩ := red_lift u₀
  obtain ⟨c,rfl⟩ := (atPlace q).surjective c
  have h' : Red (v.pt (algebraMap _ _ c)) u := by
    rw [v.pt.commutes,← from_arch q v.K, ← eu]
    exact hc.map_alg v.K
  have ra : Red (v.pt (a r)) u := h'.congr (by
    have d := (h'.close h).mpr rfl
    rw [← map_sub,v.norm_pt] at d ⊢
    rwa [← a.commutes, ← map_sub,pins])
  rw [← v.norm_pt,map_sub,map_one,map_mul,map_pow, ← Red.close_iff]
  have du : u * u^(m-1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hm,uz]
  exact du ▸ ra.mul (h.pow _)

lemma sound (p : Projects s) (h : Thin q s)
    (hm : ¬ q.val ∣ m) (hi : IsTameGen σ)
    (hg : Above σ g) (fix : g s = s)
    (prox : ∀ v : Widget q L, v.Gauss s → v.Prox g id)
    (a : L ≃ₐ[ℂ] L) (comm : ∀ b, g (a b) = a (g b))
    (pins : ∀ v : Widget q L, v.Gauss s → ∀ b, v (a b) = v b)
    (hx : x.Clean ℂ) (he : Kum.map g x = x) :
    ∃ b, (Kum.map a x - x).Rep b ∧ p.Normal q b ∧
      ∀ i : Spot q, ∀ P : p.Point i, Sound (E q) P m b := by
  have pos := prime_pos hm
  obtain ⟨b,hb,nb⟩ := p.exists_normal q pos x
  obtain ⟨r,e⟩ := ((hb.map g).eq_iff hb).mp he
  let D : L →* L := (a : L →* L) * powMonoidHom (m-1)
  have n : p.Normal q (D b) := by
    intro v hv
    change v (a b * b^(m-1)) = _
    rw [map_mul,pins _ hv,map_pow,nb _ hv,one_pow,mul_one]
  have neg : (m-1) • x = -x := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul,Nat.sub_add_cancel pos,x.kill]
  have rep : (Kum.map a x - x).Rep (D b) := by
    rw [sub_eq_add_neg, ← neg]
    exact (hb.map a).add (hb.pow _)
  refine ⟨_,rep,n,fun i P => ?_⟩
  obtain ⟨_,f,d⟩ := fits h P
  refine f.thin_sound hm d hi hg fix prox ((hx.linear a a.commutes).sub hx) rep n
    (r := D r) ?_ (fun v hv => near pos (prox v hv) a (pins v hv) (nb v hv) e)
  rw [← map_pow, ← map_mul,e]
  change g (a b * b^(m-1)) = a (g b) * _
  rw [map_mul,map_pow,comm]; rfl

end Thin
end Models
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
