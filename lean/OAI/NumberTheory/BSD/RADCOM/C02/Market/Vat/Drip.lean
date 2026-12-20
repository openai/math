module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Retail

/-!
# Passing local comparisons to final cost

`Drip` relates an observable depending on replication, sample and
panel, to a real number obtained by limiting through sample, then
taking mean over samples, finally limiting through replication.
Requires that these limits exist and the sample values are bounded.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

variable {K α β : Type} [Field K] [NumberField K]
variable {D : Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+}
variable (T : TPM.Table B u)

def Drip (v : Flavor K) (f : ℕ → TPM.Sample B u v → B.Packet v → ℝ) (a : ℝ) : Prop :=
  ∃ g : ℕ → TPM.Sample B u v → ℝ, (∀ n, 0 < n → Mean.Bounded (g n)) ∧
    (∀ n, 0 < n → ∀ s, Tendsto (f n s) s.f.toFilter (𝓝 (g n s))) ∧
    Tendsto (fun n => (T.mean v).avg (g n)) vat.toFilter (𝓝 a)

namespace Drip

variable {v : Flavor K} {f g : ℕ → TPM.Sample B u v → B.Packet v → ℝ} {a b : ℝ}

lemma on_sample {f : TPM.Sample B u v → ℝ} (h : Mean.Bounded f) :
    Drip T v (fun _ s _ => f s) ((T.mean v).avg f) :=
  ⟨_,fun _ _ => h,fun _ _ _ => tendsto_const_nhds,tendsto_const_nhds⟩

lemma given (h : ∀ n, 0 < n → ∀ s, Tendsto (f n s) s.f.toFilter (𝓝 a)) :
    Drip T v f a :=
  ⟨_,fun _ _ => .const a,h, by simpa only [Mean.const] using
    (tendsto_const_nhds (x:=a) (f:=vat.toFilter))⟩

lemma const (a : ℝ) : Drip T v (fun _ _ _ => a) a := given T fun _ _ _ => tendsto_const_nhds

variable {T}

lemma add (h : Drip T v f a) (k : Drip T v g b) :
    Drip T v (fun n s i => f n s i + g n s i) (a+b) := by
  obtain ⟨p,bp,tp,lp⟩ := h
  obtain ⟨q,bq,tq,lq⟩ := k
  exact ⟨_, fun n hn => (bp n hn).add (bq n hn), fun n hn s =>
    (tp n hn s).add (tq n hn s), by simp only [Mean.add]; exact lp.add lq⟩

lemma const_mul (h : Drip T v f a) (r : ℝ) :
    Drip T v (fun n s i => r * f n s i) (r*a) := by
  obtain ⟨p,bp,tp,lp⟩ := h
  exact ⟨_, fun n hn => (bp n hn).const_mul r, fun n hn s =>
    (tp n hn s).const_mul r, by simp only [Mean.const_mul]; exact lp.const_mul r⟩

lemma div (h : Drip T v f a) (r : ℝ) :
    Drip T v (fun n s i => f n s i / r) (a/r) := by
  simpa only [div_eq_inv_mul] using h.const_mul r⁻¹

lemma le (h : Drip T v f a) (k : Drip T v g b)
    (e : ∀ n, 0 < n → ∀ s, ∀ᶠ i in s.f.toFilter, f n s i ≤ g n s i) :
    a ≤ b := by
  obtain ⟨p,bp,tp,lp⟩ := h
  obtain ⟨q,bq,tq,lq⟩ := k
  apply le_of_tendsto_of_tendsto lp lq
  filter_upwards [vat_pos] with n hn
  exact (T.mean v).mono (bp n hn) (bq n hn)
    (fun s => le_of_tendsto_of_tendsto (tp n hn s) (tq n hn s) (e n hn s))

lemma le_all (h : Drip T v f a) (k : Drip T v g b)
    (e : ∀ n, 0 < n → ∀ s i, f n s i ≤ g n s i) : a ≤ b :=
  h.le k fun n hn s => .of_forall (e n hn s)

lemma eq (h : Drip T v f a) (k : Drip T v g b)
    (e : ∀ n, 0 < n → ∀ s i, f n s i = g n s i) : a = b :=
  le_antisymm (h.le_all k fun n hn s i => (e n hn s i).le)
    (k.le_all h fun n hn s i => (e n hn s i).ge)

end Drip

variable [Finite α]

def observe (v : Flavor K) (x : XCfg D.S K α) :
    ℕ → TPM.Sample B u v → B.Packet v → ℝ :=
  match v with
  | .cold => fun _ s _ => (coldRep s).price x
  | .fin _ => fun _ s _ => (hotRep s).price x
  | .arch _ => fun n _ i => high standard n i.2 x

lemma drip [Nonempty α] [TPM.Buckets] (v : Flavor K) {x : XCfg D.S K α} (hx : x.Valid) :
    Drip T v (observe v x) (retail T v x) := by
  cases v with
  | cold => exact .on_sample T ((Frost.bounded _ hx).comp coldRep)
  | fin _ => exact .on_sample T ((Frost.bounded _ hx).comp hotRep)
  | arch σ =>
    exact ⟨_, fun _ hn => pour_bounded T standard hn hx _,
      fun _ hn => pour_spec T standard hn hx, Retail.lim_arch T hx σ⟩

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
