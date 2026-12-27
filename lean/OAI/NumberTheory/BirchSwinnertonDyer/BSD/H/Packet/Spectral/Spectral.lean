module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Realize.Spectral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.PrefixGate.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Twist.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Germ

@[expose] public section
noncomputable section

/-!
The spectral ring used in gate tests: inks and levels.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Spectral

open NumberField Gates

variable {K : Type} [Field K] [NumberField K]
  {p : Nat.Primes} {A : BandAlg (CPlus p)} {e : Axis}

variable (K A e) in
/-- The spectral ring, nonnegative horizontal spectrum. -/
abbrev Ring : Type := (A.twistPrism K).nonnegative e

variable (K A) in
abbrev Ambient := Twist (Font p A) K

local notation "R" => Ring K A e
local notation "T" => Ambient K A

lemma listen_val (x : R) (P : Page) (I : Band) :
    (listen I x).val = A.twistProj P (I.cell e) x := by
  rw [Realize.listen_val _ _ P,BandAlg.twistPrism_proj]

lemma scalar {x : R} {c : 𝓞 K} (hx : x.val = Twist.inc _ c) :
    PrefixGate.Scalar x := by
  intro I y
  apply Subtype.ext
  rw [listen_val _ default, MulMemClass.coe_mul,MulMemClass.coe_mul,hx,
    listen_val _ default,BandAlg.twistProj_inc_mul]

private def Slice (f : R →+ R) :=
  ∃ (P : Page) (U : Cell), ∀ x, (f x).val = A.twistProj P U x.val

private lemma low (a) : Slice (lo a : R →+ R) := by
  refine ⟨default,?_⟩
  by_cases ha : 0 < a
  · exact ⟨_,fun x => (Realize.lo_pos x default ha).trans (BandAlg.twistPrism_proj ..)⟩
  · exact ⟨⊥,fun x => by rw [Realize.lo_nonpos _ ha,BandAlg.twistProj_bot]; rfl⟩

private lemma high (l a b) : Slice (up l a b : R →+ R) :=
  ⟨_,_,fun x => (Realize.up_val x a b (Realize.fits_sheet l l rfl)).trans
    (BandAlg.twistPrism_proj ..)⟩

def ink (D : T → Prop) (zero : D 0)
    (add : ∀ {x y}, D x → D y → D (x+y))
    (neg : ∀ {x}, D x → D (-x))
    (proj : ∀ {x}, D x → ∀ P U, D (A.twistProj P U x)) :
    Gates.Ink R where
  holds x := D x.val
  zero := zero
  add := add
  neg := neg
  lo h a := by obtain ⟨P,U,g⟩ := low (K := K) (A := A) (e := e) a; rw [g]; exact proj h _ _
  up h l a b := by
    obtain ⟨P,U,g⟩ := high (K := K) (A := A) (e := e) l a b
    rw [g]
    exact proj h _ _

variable (A e) in
def tag (σ : K →+* CPlus p) : FilterInk R where
  ink n := ink (Twist.Tag 0 σ n) .zero Twist.Tag.add Twist.Tag.neg Twist.Tag.proj
  mix _ _ _ _ hx hy := Twist.Tag.mul hx hy
  all _ := Twist.Tag.zero_order
  lower h _ hx := Twist.Tag.mono hx h

variable (K A e) in
def quiet : FilterInk R where
  ink n := ink (fun x => n ≠ 0 → x ∈ Twist.hush p K A)
    (fun _ => zero_mem _)
    (fun hx hy ne => add_mem (hx ne) (hy ne))
    (fun hx ne => neg_mem (hx ne))
    (fun hx P U ne => Twist.proj_hush P U (hx ne))
  mix m n _ _ hx hy ne := by
    by_cases h : m = 0
    · exact Ideal.mul_mem_left _ _ (hy (by omega))
    · exact Ideal.mul_mem_right _ _ (hx h)
  all _ ne := (ne rfl).elim
  lower h _ hx ne := hx (by omega)

lemma tag_iff (σ : K →+* CPlus p) (n) (x : R) :
    tag A e σ n x ↔ Twist.Tag 0 σ n x.val := Iff.rfl

lemma quiet_iff (x : R) :
    quiet K A e 1 x ↔ x.val ∈ Twist.hush p K A := by
  change (1 ≠ (0:ℕ) → _) ↔ _
  simp

open PrefixGate

/-- Level d in all positive frequencies. -/
def Level (d : ℕ) (x : R) : Prop :=
  ∀ I, (listen I x).val ∈ Twist.blot ((p.val : T)^d)

variable {S : Type} [CommRing S] {f : Ambient K A →+* S}

private lemma proj_quot (hf : Twist.Hushed f) (c : 𝓞 K) (P : Page) (U : Cell) :
    ∃ g : S →+ S, Respects (f (Twist.inc _ c)) g ∧
      ∀ x, f (A.twistProj P U x) = g (f x) := by
  let F := f.toAddMonoidHom
  let G := F.comp (A.twistProj P U).toAddMonoidHom
  have h : F.ker ≤ G.ker :=
    fun x hx => (hf.ker _).mpr (Twist.proj_hush _ _ ((hf.ker x).mp hx))
  obtain ⟨g,hg⟩ := (F.liftOfSurjective hf.surj).symm.surjective ⟨G,h⟩
  have eq : G = g.comp F := congrArg Subtype.val hg.symm
  have ok (x) : f (A.twistProj P U x) = g (f x) := DFunLike.congr_fun eq x
  refine ⟨g,?_,ok⟩
  rintro x
  obtain ⟨x,rfl⟩ := hf.surj x
  rw [← map_mul,← ok,← ok,BandAlg.twistProj_inc_mul,map_mul]

variable [Places K] {c : 𝓞 K}

private lemma reflect (hf : Twist.Hushed f) (hc : Twist.Pin p c) (P : Page) (U : Cell)
    {x : T}
    (hx : f (Twist.inc _ c) ∣ f (A.twistProj P (U.dilate p.val) (x^p.val))) :
    f (Twist.inc _ c) ∣ f (A.twistProj P U x) := by
  have h := map_dvd f ((hc.tw_dvd_p A).trans (Twist.proj_pow A P U x))
  rw [map_sub,map_pow f] at h
  exact (hf.reduced hc _).mp ((dvd_sub_right hx).mp h)

omit [Places K] in
private lemma level_iff (hf : Twist.Hushed f) (d : ℕ) (x : R) :
    Level d x ↔ PrefixGate.Level p.val (f.comp (Subring.subtype _)) d x := by
  unfold Level PrefixGate.Level
  simp only [← hf.dvd,map_pow,map_natCast]
  rfl

private lemma workshop (hf : Twist.Hushed f) (hc : Twist.Pin p c)
    (hp : PrimeChoice p.val) {π : R} (hπ : π.val = Twist.inc _ c) :
    Nonempty (Workshop p.val π (f.comp (Subring.subtype _))) := by
  let ρ : R →+* S := f.comp (Subring.subtype _)
  have c_eq : ρ π = f (Twist.inc _ c) := congrArg f hπ
  choose g respects spec using proj_quot hf c
  have dc (t : R →+ R) (h : Slice t) : Descends ρ π t := by
    obtain ⟨P,U,e⟩ := h
    refine ⟨g P U,c_eq.symm ▸ respects P U,fun x => ?_⟩
    exact (congrArg f (e x)).trans (spec P U x)
  change Nonempty (Workshop _ _ ρ)
  exact ⟨{
    hp := hp
    pi_div := by rw [c_eq]; simpa using map_dvd f (hc.tw_dvd_p A)
    p_div := by
      obtain ⟨N,hN⟩ := hc.p_dvd_pow
      refine ⟨N,?_⟩
      rw [c_eq]
      simpa using map_dvd f (map_dvd (Twist.inc _) hN)
    p_reg := hf.regular_p.left
    low t := dc _ (low t)
    high l a b := dc _ (high l a b)
    hear I := g default (I.cell e)
    respects I := by rw [c_eq]; exact respects _ _
    compat I x := (congrArg f (listen_val _ default _)).trans (spec _ _ x)
    reflect I J a b x := by
      obtain ⟨x,rfl⟩ := hf.surj x
      rw [c_eq,← map_pow,← spec,← spec]
      have eq : (J.cell e).dilate p.val = I.cell e := by
        unfold Band.cell
        rw [Cell.dilate_band (Nat.cast_pos.mpr hp.prime.pos),a,b]
      rw [← eq]
      exact reflect hf hc _ _
  }⟩

/-- Level recovery for a simultaneous uniformizer. -/
lemma recover (hc : Twist.Pin p c) (hp : PrimeChoice p.val)
    {π : R} (hπ : π.val = Twist.inc _ c) :
    Recover p.val π Level := by
  obtain ⟨S,_,f,hf⟩ := Twist.exists_hushed p K A
  obtain ⟨w⟩ := workshop hf hc hp hπ
  intro h hfine x y pow d g i
  exact (level_iff hf ..).mpr (w.recover h hfine x y pow d ((level_iff hf ..).mp g) i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Spectral
