module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CalSector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.API

@[expose] public section
noncomputable section

/-!
Elementary capacity and cutting of packets.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

lemma Sector.mass (s : Sector) : SectorMass s.axis s.dirs s.share := by
  intro I
  have eq : {q | horizontal s.axis q ∈ I.range ∧ ∀ d ∈ s.dirs, pitch d q ≤ 0} =
      s.region ∩ horizontal s.axis ⁻¹' I.range := by
    ext q
    exact ⟨fun h => ⟨⟨I.pos.trans h.1.1,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  rw [eq,s.share_formula,mul_comm]

open NumberField

variable {F K A B L : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {b : Basis K} {g : K →ₐ[ℚ] F} {r : Request}

namespace Possible
variable {q : Quote}

lemma E_nonneg (h : Possible b g r q) : 0 ≤ q.E := by
  obtain ⟨p,_,rfl⟩ := h
  exact div_nonneg (p.stock.entropy_nonneg _) (Nat.cast_nonneg _)

lemma E_le (h : Possible b g r q) (hn : 0 < r.side) :
    q.E ≤ r.sector.share * ((Module.finrank ℚ K : ℝ) * r.width) := by
  obtain ⟨p,hp,rfl⟩ := h
  apply (div_le_iff₀' (size_pos p.Lane)).2
  exact Stock.sector_cube (x := fun i a => a i) g (fun _ _ _ _ h => h)
    hp.free (fun i a ha => hp.cube a ha i) r.sector.mass hn

lemma D_nonneg (h : Possible b g r q) (hr : r.Regular) :
    0 ≤ r.D (Module.finrank ℚ K) q := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨hn,k,hk,hd,hle⟩ := hr
  apply sub_nonneg.mpr
  apply (div_le_iff₀' (size_pos p.Lane)).2
  exact Stock.sector_cap (x := fun i a => a i) (p := ⟨k,hk⟩) (fun _ _ _ _ h => h)
    hp.free (fun i a ha => hp.cube a ha i) hp.tagged r.sector.mass hn hd hle

lemma restamp (h : Possible b g r q) {s : Stamp} (hs : s.Sub r.stamp) :
    Possible b g {r with stamp := s} q := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p,⟨hp.ready,hp.free,hp.cube,
    fun i => ((hp.tagged i).order hs.2).narrow hs.1.1 hs.1.2⟩,rfl⟩

lemma enlarge (h : Possible b g r q) {N} (hN : r.side ≤ N) :
    Possible b g (r.resize N) q := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p,⟨hp.ready,hp.free,fun a ha i => (hp.cube a ha i).mono hN,hp.tagged⟩,rfl⟩

lemma restrict_wide (h : Possible b g r q) {s : Sector} (he : s.axis = r.sector.axis)
    (hdirs : ∀ v ∈ s.dirs, v ≠ 0 → v ∈ r.sector.dirs) :
    Possible b g {r with sector := s} q := by
  rcases s with ⟨e,T⟩
  change e = _ at he
  subst e
  obtain ⟨p,hp,rfl⟩ := h
  refine ⟨p, ⟨hp.ready, ?_, hp.cube, hp.tagged⟩, rfl⟩
  intro v hv
  by_cases z : v = 0
  · exact z.symm ▸ p.stock.entropy_zero
  exact hp.free v (hdirs v hv z)

lemma h_nonneg (h : Possible b g r q) : 0 ≤ q.h := by
  obtain ⟨p,_,rfl⟩ := h
  exact div_nonneg p.stock.height_nonneg (Nat.cast_nonneg _)

lemma zero (r : Request) (h : 0 < r.side) : Possible b g r ⟨0,0⟩ := by
  let X := Stock.full F Unit
  let x (_ _ : Unit) : 𝓞 K := 0
  have free d : (X.map x).entropy d = 0 := X.free_mapped (X.entropy_eq_zero _) _
  have k : Shows b g r X x :=
    ⟨fun d _ => free d, fun _ _ _ => InCube.zero _ _ h, fun _ => .const _⟩
  obtain ⟨q,hq,hE,hH⟩ := k.possible
  have : size Unit = 1 := by simp [size]
  rw [free,this,one_mul] at hE
  rw [this,one_mul,show X.height = 0 from Stock.height_full] at hH
  have z : q = ⟨0,0⟩ := Quote.ext hE (hH.antisymm hq.h_nonneg)
  exact z ▸ hq

private lemma show_cut {X : Stock F A} {x : A → L → 𝓞 K} {v}
    (h : Shows b g r X x) (hv : X.entropy v = 0) :
    Shows b g (r.cut v) X x := by
  refine ⟨?_, h.cube, h.tag⟩
  intro d hd
  rcases (Sector.mem_dirs_cut _ _ _).mp hd with rfl | hd
  · exact X.free_mapped hv _
  · exact h.free _ hd

lemma cut (h : Possible b g r q) (v) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₁ q₂, Possible b g (r.cut v) q₁ ∧ Possible b g (r.cut (-v)) q₂ ∧
      q₁.E + q₂.E = q.E ∧ q₁.h + q₂.h ≤ q.h + ε := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨Y,I,_,_,Z,_,_,c,c',hv,hv',hE,hH⟩ :=
    p.stock.cut r.sector.axis v (mul_pos (size_pos p.Lane) hε)
  obtain ⟨q₁,h₁,hE₁,hH₁⟩ := (show_cut (hp.shows.continues c) hv).possible
  obtain ⟨q₂,h₂,hE₂,hH₂⟩ := Shows.replicas Z
    (fun i => show_cut (hp.shows.via (c' i)) hv')
  rw [size_card (L := I)] at hE₂ hH₂
  refine ⟨_,_,h₁,h₂,mul_left_cancel₀ (size_pos p.Lane).ne' ?_,
    (mul_le_mul_iff_right₀ (size_pos p.Lane)).mp ?_⟩
  · rw [mul_add,hE₁,hE₂,size_mul_E]
    exact hE
  · rw [mul_add,mul_add,size_mul_h]
    exact (add_le_add hH₁ hH₂).trans hH

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Possible
