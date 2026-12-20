module
public import OAI.NumberTheory.BSD.Prob.Penalty.OK

set_option autoImplicit false
open Filter Topology

namespace OAI.NumberTheory.BSD

variable {L : Type*} [Min L] [Max L] [Bot L] [Top L]
    {r : L → ℝ} {W : ℝ → Penalty L → ℝ}

public theorem PressureAx.of_tendsto {ι : Type*} {f : Filter ι} [f.NeBot]
    {rs : ι → L → ℝ} {Ws : ι → ℝ → Penalty L → ℝ}
    (hr : ∀ x, Tendsto (fun i => rs i x) f (𝓝 (r x)))
    (hW : ∀ t p, Tendsto (fun i => Ws i t p) f (𝓝 (W t p)))
    (h : ∀ i, PressureAx (rs i) (Ws i)) :
    PressureAx r W := by
  have eq {a b} {u v : ι → ℝ} (hu : Tendsto u f (𝓝 a)) (hv : Tendsto v f (𝓝 b))
      (he : ∀ i, u i = v i) : a = b :=
    tendsto_nhds_unique (hu.congr he) hv
  exact {
    r_bot := eq (hr _) tendsto_const_nhds fun i => (h i).r_bot
    r_inf_bot x := eq (hr _) tendsto_const_nhds fun i => (h i).r_inf_bot x
    r_inf_top x := eq (hr _) (hr _) fun i => (h i).r_inf_top x
    r_inf_comm x y := eq (hr _) (hr _) fun i => (h i).r_inf_comm x y
    r_val x y := eq ((hr _).add (hr _)) ((hr _).add (hr _)) fun i => (h i).r_val x y
    nonneg t p := ge_of_tendsto' (hW t p) fun i => (h i).nonneg t p
    swap t p q s := eq (hW _ _) (hW _ _) fun i => (h i).swap t p q s
    merge t _ _ ha hb x p := eq (hW _ _) (hW _ _) fun i => (h i).merge t ha hb x p
    top t _ ha p := eq (hW _ _) (hW _ _) fun i => (h i).top t ha p
    bot t _ ha p := eq (hW _ _) (hW _ _) fun i => (h i).bot t ha p
    move t _ ha x y p := le_of_tendsto_of_tendsto'
      ((hW _ _).sub (hW _ _)) (((hr x).sub (hr (x ⊓ y))).const_mul _)
      fun i => (h i).move t ha x y p
    sort_pair t p q := le_of_tendsto_of_tendsto'
      ((hW _ _).add (hW _ _)) ((hW _ _).add (hW _ _)) fun i => (h i).sort_pair t p q
  }

open Function

private theorem surj {α β : Type*} {f : α → β} (hf : Surjective f) (p : Penalty β) :
    ∃ q, Penalty.push q f = p := by
  obtain ⟨q, -, h⟩ := p.exists_push (fun _ => True) f (by simpa using fun x (_ : x ∈ p) => hf x)
  exact ⟨q,h⟩

public theorem PressureAx.of_surjective_pullback
    {M : Type*} [Min M] [Max M] [Bot M] [Top M]
    (f : M → L) (hf : Surjective f) (fb : f ⊥ = ⊥) (ft : f ⊤ = ⊤)
    (fi : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (fs : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (h : PressureAx (fun x => r (f x)) (fun t p => W t (p.push f))) :
    PressureAx r W where
  r_bot := by simpa [fb] using h.r_bot
  r_inf_bot x := by obtain ⟨x,rfl⟩ := hf x; simpa [fi, fb] using h.r_inf_bot x
  r_inf_top x := by obtain ⟨x,rfl⟩ := hf x; simpa [fi, ft] using h.r_inf_top x
  r_inf_comm x y := by
    obtain ⟨x,rfl⟩ := hf x; obtain ⟨y,rfl⟩ := hf y
    simpa [fi] using h.r_inf_comm x y
  r_val x y := by
    obtain ⟨x,rfl⟩ := hf x; obtain ⟨y,rfl⟩ := hf y
    simpa [fi, fs] using h.r_val x y
  nonneg t p := by obtain ⟨p,rfl⟩ := surj hf p; exact h.nonneg t p
  swap t p q s := by
    obtain ⟨p,rfl⟩ := surj hf p; obtain ⟨q,rfl⟩ := surj hf q; obtain ⟨s,rfl⟩ := surj hf s
    simpa using h.swap t p q s
  merge t _ _ ha hb x p := by
    obtain ⟨x,rfl⟩ := hf x; obtain ⟨p,rfl⟩ := surj hf p
    simpa using h.merge t ha hb x p
  top t _ ha p := by obtain ⟨p,rfl⟩ := surj hf p; simpa [ft] using h.top t ha p
  bot t _ ha p := by obtain ⟨p,rfl⟩ := surj hf p; simpa [fb] using h.bot t ha p
  move t _ ha x y p := by
    obtain ⟨x,rfl⟩ := hf x; obtain ⟨y,rfl⟩ := hf y; obtain ⟨p,rfl⟩ := surj hf p
    simpa [fi] using h.move t ha x y p
  sort_pair t p q := by
    obtain ⟨p,rfl⟩ := surj (hf.prodMap hf) p
    obtain ⟨q,rfl⟩ := surj hf q
    simpa [fi, fs] using h.sort_pair t p q

end OAI.NumberTheory.BSD
