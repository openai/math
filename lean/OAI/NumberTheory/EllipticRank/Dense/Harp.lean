module
public import OAI.NumberTheory.EllipticRank.Dense.Echo
public import OAI.NumberTheory.EllipticRank.Dense.Ribbon

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Marquee
variable {z : Plates true} {s t : Slot} {x y : ℝˢ} {m : Marquee z} {U : (z.V 1).Sub}

variable [Pages z]

include m in
/-- Small scalars on slot. -/
lemma scansion (hs : z.Live s) (n : ℕˢ) (mn : z.G.Mod n) :
    z.br s (z.vert (z.natMat n)) = Hom.scalar _ (Runner.num n mn) := by
  have p := z.pass_nat hs.mu hs.mu (i:=n) (by trop [z.logSize_small mn])
  have e := z.ev_vx hs p
  rw [z.ev_self hs,Hom.comp_id,Hom.id_comp] at e
  change z.ver .. = _
  rw [← e]
  ext a
  apply m.enter_inj
  rw [m.enter_nat p, ← smul_el,Dense.map_smul,← wheel_nat]
  rw [show (n : ℤˢ) = (Runner.num n mn : ℤˢ) from rfl,m.paddle.wheel.small,smul_el]

include m in
/-- Fork from gate interpolation. -/
lemma phrase {k} (mk : z.G.Mod (Polar.samples k)) (f : z.Ribbon)
    (hs : z.Live s) (j a) (beat : z.Beat (j+1) a)
    (gate : (z.br s (f.gate j)).image (m.reach U s.mu) ≤ m.reach U s.mu)
    (calm : z.CalmReel x a) (mx : z.d.Mod x) :
    Polar.Fork mk (m.reach U s.mu) (z.br s (f.read a))
      (fun i => z.br s (f.read (z.wind j a (hval i)))) := by
  have g := f.gate_cheap j
  have l := (calm.fst j).cheap f mx
  have r := (calm.diff j).cheap f (by trop)

  refine ⟨z.br s (f.read (z.half₀ j a)), z.br s (f.read (z.half₁ j a)),_,gate,?_,?_⟩
  · rw [f.split j a beat,z.br_add hs l (g.mul r),z.br_mul hs g r]
  intro i
  dsimp only; rw [f.wind]
  have n := Runner.mod_val i mk
  have v : z.CheapB (z.vert (z.natMat (hval i))) :=
    (z.cheapB_vert _).mpr (by trop [z.logSize_small n])
  constructor
  · rw [z.br_add hs l (v.mul r),z.br_mul hs v r,m.scansion hs _ n]
    rfl
  · rw [← z.br_mul hs g (l.add (v.mul r)),← z.br_mul hs (l.add (v.mul r)) g,f.gate_comm]

/-- Height budget per level. -/
@[internal] def toll (x : ℝˢ) (k j : ℕˢ) := x + ((k:ℝˢ) - j) * ((k:ℝˢ)+1)⁻¹

omit [Pages z] in
lemma toll_mod (mx : z.d.Mod x) {k j : ℕˢ} (e : j ≤ k) : z.d.Mod (toll x k j) := by
  have : (j:ℝˢ) ≤ k := hnatCast_le.mpr e
  unfold toll; trop

omit [Pages z] in
lemma toll_step {i k : ℕˢ} (mi : z.G.Mod i) (mk : z.G.Mod k) (x j) :
    toll x k (j+1) + z.logSize i + 1/z.n + 1/z.n ≤ toll x k j := by
  have b : z.logSize i + 1/z.n + 1/z.n ≤ ((k:ℝˢ)+1)⁻¹ := by
    trop [z.logSize_small mi,z.sharp_ge]
  unfold toll; push_cast; linarith only [b]

variable [PlusPage z]

section
variable {f : z.Ribbon} {k : ℕˢ} (r : Polar.Ready z.G k) (fit : f.Fit k)
  (hs : z.Live s) (h : m.Full U) (heard : m.Hear U s)
  (preserve : ∀ j < k, (z.br s (f.gate j)).image (m.reach U s.mu) ≤ m.reach U s.mu)

include r fit hs h heard preserve

/-- Branch stability, integral case (`Polar`). -/
lemma stable_ok {A} (o : z.OkB A) (c : z.d.Mod (z.htB A)) :
    (z.br s A).image (m.reach U s.mu) ≤ m.reach U s.mu := by
  obtain ⟨a,calm,beat,eq⟩ := Params.Ribbon.unpack fit A o
  let ok j b := z.Beat j b ∧ z.CalmReel (toll (z.htB A) k j) b
  obtain ⟨next,en⟩ : ∃ next : (ℕˢ ⟶ᵢ z.Reel ⟶ᵢ HFin (Polar.samples k) ⟶ᵢ z.Reel),
      ∀ j b i, next j b i = z.wind j b (hval i) := by
    standardize; exact ⟨_,fun _ _ _ => rfl⟩

  have lok : Legal ok := by
    obtain ⟨p,e⟩ : ∃ p : (ℕˢ ⟶ᵢ IPred z.Reel), ∀ j a, ok j a ↔ a ∈ p j := by
      unfold ok; standardize; exact ⟨_,fun _ _ => Iff.rfl⟩
    rw [show ok = fun j a => a ∈ p j by funext j a; exact propext (e j a)]
    legal
  have : Flat (z.X s) := m.flat hs.mu
  rw [← eq]
  refine Polar.stable r _ ok (fun b => z.br s (f.read b)) next ?_ ?_ a
    ⟨beat,by simpa [toll]⟩ lok
  · intro b p
    rw [f.flat b p.1]
    exact heard.ver h hs (p.2 0).1
      (by trop [(p.2 0).2,toll_mod c (show (0:ℕˢ) ≤ k by standardize; omega)])
  · intro j b e p
    simp only [en]
    refine ⟨fun i => ⟨Params.Ribbon.beat_wind _ _ _, p.2.wind _ _
      (toll_step (Runner.mod_val i r.samples_mod) r.mod _ _)⟩,
      phrase r.samples_mod f hs j b p.1 (preserve j e) p.2 (toll_mod c (hnat_lt.mp e))⟩

/-- Clear denominator. -/
lemma stable_br {A} (cheap : z.CheapB A) :
    (z.br s A).image (m.reach U s.mu) ≤ m.reach U s.mu := by
  obtain ⟨b,b0,w,o,g,p⟩ := z.clearB A
  have bb := z.ok_scalar w
  have t : z.d.Mod (z.ht (z.scalar b)) := by trop [z.ht_scalar b]
  have c : z.Cheap (z.scalar b) := by trop [z.price_le bb]
  have inj := (z.ver_scalar_bijective hs c b0).1
  have carry : (z.ver s (z.scalar b)).image (m.reach U s.mu) = m.reach U s.mu := by
    apply Sub.eq_of_le_of_dim_ge (heard.ver h hs bb t)
    rw [inj.dim_image]
  rw [← Sub.leak_eq_zero,← inj.leak_image,carry,← Hom.image_comp,
    ← z.br_smul hs c cheap,Sub.leak_eq_zero]
  exact stable_ok r fit hs h heard preserve o (by trop)

end
end Marquee
end OAI.NumberTheory.RankCircuits.Square
