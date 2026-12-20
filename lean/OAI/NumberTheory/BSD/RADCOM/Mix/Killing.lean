module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Shorten
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Bpjt
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Sector
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction

/-!
# Transfer on the back
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

variable [BackAPI] {T : Tower} {W : Coh} [W.Zonal] {a : ℕ} (M : Mix T W a) [M.Transfer]
variable {b : Frame a} {Q d : HMat ℕ} {m : LitMult T.E}

section
variable {ι : Type} [Fintype ι] {e : ι → HMat ℕ} {t : ι → LitMult T.E}

/-- Kernel transfer. -/
lemma kill (hd : b.Fits Q d) (hm : Adm d m)
    (he : ∀ i, b.Fits Q (e i)) (ht : ∀ i, Adm (e i) (t i))
    (him : ImgLE (Q.onSet b.mark) d m e t)
    {U} (hU : U ≤ (M.H b Q).full)
    (hu : ∀ i, U ≤ (M.short b Q (e i) (t i)).ker) :
    U ≤ (M.short b Q d m).ker := by
  rw [short, ← Ob.orth_le_orth_iff hU, (M.mult_on ..).orth_ker]
  apply le_trans (M.im_le hd hm he ht him)
  refine Finset.sup_le fun i _ => ?_
  rw [← (M.mult_on ..).orth_ker]
  exact Ob.orth_anti _ (hu i)

variable {p : Nat.Primes} {h : ℝ}
local notation "v" => W.place p

/-- Kernel transfer on a zone. -/
lemma kill_zone (hp : T.E.Good p) (hh : 0 ≤ h) {S : Zone (some p)}
    (hd : b.Fits Q d) (hm : Adm d m)
    (he : ∀ i, b.Fits Q (e i)) (ht : ∀ i, Adm (e i) (t i))
    (him : ∀ w ∈ S, ImgLEAt w h (Q.onSet b.mark) d m e t)
    {U} (hu : ∀ i, U ≤ (M.redShort v h b Q (e i) (t i)).ker) :
    (W.bpjt S ((v).bred h (M.obj b Q))).map U ≤ (M.redShort v h b Q d m).ker := by
  rw [Coh.Place.bred, W.bpjt_back, ← (W.project_on ..).map_le_orth_iff,
    redShort, (M.redMult_on ..).orth_ker]
  apply le_trans (M.im_le_at hp hh hd hm he ht him)
  refine Finset.sup_le fun i _ => ?_
  rw [← (M.redMult_on ..).orth_ker]
  exact Ob.orth_anti _ (hu i)

/-- Kernel transfer on a reduction. -/
lemma kill_at (hp : T.E.Good p) (hh : 0 ≤ h)
    (hd : b.Fits Q d) (hm : Adm d m)
    (he : ∀ i, b.Fits Q (e i)) (ht : ∀ i, Adm (e i) (t i))
    (him : ∀ w, ImgLEAt (q := p) w h (Q.onSet b.mark) d m e t)
    {U} (hU : U ≤ ((v).bred h (M.obj b Q)).full)
    (hu : ∀ i, U ≤ (M.redShort v h b Q (e i) (t i)).ker) :
    U ≤ (M.redShort v h b Q d m).ker := by
  have k := M.kill_zone hp hh (S := ⊤) hd hm he ht (fun w _ => him w) hu
  rwa [W.bpjt_top (by rw [Coh.Place.bred, Ob.front_back]; exact (v).local_red hh _),
    Ob.map_id, inf_of_le_left hU] at k

end

section
variable {d₁ d₂ : HMat ℕ} {m₁ m₂ : LitMult T.E}

lemma ker_le (hd : b.Fits Q d) (hm : Adm d m)
    (h₁ : b.Fits Q d₁) (g₁ : Adm d₁ m₁)
    (him : ImgLE (Q.onSet b.mark) d m (fun _ : Unit => d₁) (fun _ => m₁)) :
    (M.short b Q d₁ m₁).ker ≤ (M.short b Q d m).ker := by
  apply M.kill hd hm (fun _ => h₁) (fun _ => g₁) him _ (fun _ => le_rfl)
  rw [← M.src_short b Q d₁ m₁]
  exact Arr.ker_le_full _

omit [BackAPI] in
private lemma fin2 {P : Fin 2 → Prop} (h₀ : P 0) (h₁ : P 1) : ∀ i, P i :=
  Fin.forall_fin_two.mpr ⟨h₀,h₁⟩

lemma inf_ker_le (hd : b.Fits Q d) (hm : Adm d m)
    (h₁ : b.Fits Q d₁) (g₁ : Adm d₁ m₁)
    (h₂ : b.Fits Q d₂) (g₂ : Adm d₂ m₂)
    (him : ImgLE (Q.onSet b.mark) d m ![d₁,d₂] ![m₁,m₂]) :
    (M.short b Q d₁ m₁).ker ⊓ (M.short b Q d₂ m₂).ker ≤ (M.short b Q d m).ker := by
  apply M.kill hd hm (fin2 h₁ h₂) (fin2 g₁ g₂) him _ (fin2 inf_le_left inf_le_right)
  rw [← M.src_short b Q d₁ m₁]
  exact inf_le_of_left_le (Arr.ker_le_full _)


variable {p : Nat.Primes} {h : ℝ}
local notation "v" => W.place p

lemma inf_ker_le_at (hp : T.E.Good p) (hh : 0 ≤ h)
    (hd : b.Fits Q d) (hm : Adm d m)
    (h₁ : b.Fits Q d₁) (g₁ : Adm d₁ m₁)
    (h₂ : b.Fits Q d₂) (g₂ : Adm d₂ m₂)
    (him : ∀ w, ImgLEAt (q := p) w h (Q.onSet b.mark) d m ![d₁,d₂] ![m₁,m₂]) :
    (M.redShort v h b Q d₁ m₁).ker ⊓ (M.redShort v h b Q d₂ m₂).ker ≤
      (M.redShort v h b Q d m).ker := by
  apply M.kill_at hp hh hd hm (fin2 h₁ h₂) (fin2 g₁ g₂) him _ (fin2 inf_le_left inf_le_right)
  rw [← M.src_redShort v h b Q d₁ m₁]
  exact inf_le_of_left_le (Arr.ker_le_full _)

variable [M.Action]

lemma inf_ker_bot
    (h₁ : b.Fits Q d₁) (g₁ : Adm d₁ m₁)
    (h₂ : b.Fits Q d₂) (g₂ : Adm d₂ m₂)
    (him : ImgLE (Q.onSet b.mark) 0 1 ![d₁,d₂] ![m₁,m₂]) :
    (M.short b Q d₁ m₁).ker ⊓ (M.short b Q d₂ m₂).ker = ⊥ := by
  have k := M.inf_ker_le h₁.ok.fits_zero .one h₁ g₁ h₂ g₂ him
  rwa [M.short_one h₁.ok, Ob.ker_id, le_bot_iff] at k

lemma inf_ker_bot_at [M.Laws] (hp : T.E.Good p) (hh : 0 ≤ h)
    (h₁ : b.Fits Q d₁) (g₁ : Adm d₁ m₁)
    (h₂ : b.Fits Q d₂) (g₂ : Adm d₂ m₂)
    (him : ∀ w, ImgLEAt (q := p) w h (Q.onSet b.mark) 0 1 ![d₁,d₂] ![m₁,m₂]) :
    (M.redShort v h b Q d₁ m₁).ker ⊓ (M.redShort v h b Q d₂ m₂).ker = ⊥ := by
  have k := M.inf_ker_le_at hp hh h₁.ok.fits_zero .one h₁ g₁ h₂ g₂ him
  rwa [M.redShort_one p hh h₁.ok, Ob.ker_id, le_bot_iff] at k

end
end OAI.NumberTheory.BSD.RADCOM.Mix
